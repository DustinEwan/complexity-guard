use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

/// Compact Tarjan-SCC + bitset transitive reachability matrix (`O((V + E) + C * V / 64)`),
/// replacing `O(V * (V + E))` dense BFS on large packages/directories.
pub(crate) struct BitReachability {
    words: usize,
    bits: Vec<u64>,
}

impl BitReachability {
    pub(crate) fn compute(n: usize, adj: &[Vec<usize>]) -> Self {
        let words = n.div_ceil(64);
        if n == 0 {
            return Self {
                words: 0,
                bits: Vec::new(),
            };
        }
        let (comp_of, comps) = tarjan_scc_indices(n, adj);
        let c_count = comps.len();
        let mut comp_bits = vec![0u64; c_count * words];
        // Tarjan emits SCCs in reverse topological order (sinks first), so iterating
        // `0..c_count` computes exact transitive bitset reachability in a single linear pass!
        for (cid, members) in comps.iter().enumerate() {
            let base = cid * words;
            for &u in members {
                comp_bits[base + (u / 64)] |= 1u64 << (u % 64);
            }
            for &u in members {
                for &v in &adj[u] {
                    let vc = comp_of[v];
                    if vc != cid {
                        let vbase = vc * words;
                        for w in 0..words {
                            comp_bits[base + w] |= comp_bits[vbase + w];
                        }
                    }
                }
            }
        }
        let mut bits = vec![0u64; n * words];
        for u in 0..n {
            let src = comp_of[u] * words;
            let dst = u * words;
            bits[dst..dst + words].copy_from_slice(&comp_bits[src..src + words]);
        }
        Self { words, bits }
    }

    #[inline]
    pub(crate) fn reaches(&self, u: usize, v: usize) -> bool {
        (self.bits[u * self.words + (v / 64)] & (1u64 << (v % 64))) != 0
    }
}

pub(crate) fn tarjan_scc_indices(n: usize, adj: &[Vec<usize>]) -> (Vec<usize>, Vec<Vec<usize>>) {
    let mut index = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut comp_of = vec![0usize; n];
    let mut comps = Vec::new();

    for start in 0..n {
        if indices[start] != usize::MAX {
            continue;
        }
        tarjan_iterative(
            start,
            adj,
            &mut index,
            &mut indices,
            &mut lowlink,
            &mut on_stack,
            &mut stack,
            &mut comp_of,
            &mut comps,
        );
    }
    (comp_of, comps)
}

#[allow(clippy::too_many_arguments)]
fn tarjan_iterative(
    start: usize,
    adj: &[Vec<usize>],
    index: &mut usize,
    indices: &mut [usize],
    lowlink: &mut [usize],
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    comp_of: &mut [usize],
    comps: &mut Vec<Vec<usize>>,
) {
    let mut frames: Vec<(usize, usize)> = vec![(start, 0)];
    indices[start] = *index;
    lowlink[start] = *index;
    *index += 1;
    stack.push(start);
    on_stack[start] = true;

    while let Some((v, next_i)) = frames.last_mut() {
        let cur = *v;
        if *next_i < adj[cur].len() {
            let w = adj[cur][*next_i];
            *next_i += 1;
            if indices[w] == usize::MAX {
                indices[w] = *index;
                lowlink[w] = *index;
                *index += 1;
                stack.push(w);
                on_stack[w] = true;
                frames.push((w, 0));
            } else if on_stack[w] && indices[w] < lowlink[cur] {
                lowlink[cur] = indices[w];
            }
        } else {
            let finished = cur;
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                lowlink[parent] = lowlink[parent].min(lowlink[finished]);
            }
            if lowlink[finished] == indices[finished] {
                pop_scc_component(finished, on_stack, stack, comp_of, comps);
            }
        }
    }
}

fn pop_scc_component(
    root: usize,
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    comp_of: &mut [usize],
    comps: &mut Vec<Vec<usize>>,
) {
    let cid = comps.len();
    let mut members = Vec::new();
    while let Some(w) = stack.pop() {
        on_stack[w] = false;
        comp_of[w] = cid;
        members.push(w);
        if w == root {
            break;
        }
    }
    comps.push(members);
}

/// Weighted dependency graph mirroring `PartitionGraph` in `formal/CodeComplexity/Models/Cohesion.lean`.
///
/// Pairwise co-location `pairCoLocation(u, v)` is `demand[u] * exposure[v]` iff `u` and `v`
/// are **dependency-unrelated** (`!reaches(u, v) && !reaches(v, u)`), and `0` whenever one
/// transitively serves the other (`trivial_optimal_of_all_related`).
#[derive(Debug, Clone)]
pub(crate) struct PartitionGraph {
    pub ids: Vec<String>,
    pub demand: Vec<u64>,
    pub exposure: Vec<u64>,
    pub edges: Vec<(usize, usize, u64)>,
    pub boundary_ceremony: u64,
}

#[derive(Debug, Clone)]
pub(crate) struct PartitionCluster {
    pub indices: Vec<usize>,
    pub total_exposure: u64,
}

#[derive(Debug, Clone)]
pub(crate) struct PartitionOutcome {
    pub trivial_cost: u64,
    pub best_cost: u64,
    pub clusters: Vec<PartitionCluster>,
}

impl PartitionGraph {
    /// Transitive reachability via Tarjan SCC + bitset DP (`O(V + E + C*V/64)`).
    fn compute_reachability(&self) -> BitReachability {
        let n = self.ids.len();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(u, v, _) in &self.edges {
            if u != v && u < n && v < n {
                adj[u].push(v);
            }
        }
        BitReachability::compute(n, &adj)
    }

    /// Exact `coLocationCost` matching Lean `PartitionGraph.coLocationCost`:
    /// sums `demand[u] * exposure[v]` over distinct same-cluster unrelated pairs `(u, v)`.
    pub(crate) fn co_location_cost(&self, part: &[usize], reaches: &BitReachability) -> u64 {
        let n = self.ids.len();
        let mut total: u128 = 0;
        for u in 0..n {
            let du = self.demand[u] as u128;
            if du == 0 {
                continue;
            }
            for v in 0..n {
                if u != v && part[u] == part[v] && !reaches.reaches(u, v) && !reaches.reaches(v, u) {
                    total += du * (self.exposure[v] as u128);
                }
            }
        }
        total.min(u64::MAX as u128) as u64
    }

    /// Exact `cutCost`: sum of weights of directed edges crossing distinct clusters.
    pub(crate) fn cut_cost(&self, part: &[usize]) -> u64 {
        let mut total: u128 = 0;
        for &(u, v, w) in &self.edges {
            if u != v && part[u] != part[v] {
                total += w as u128;
            }
        }
        total.min(u64::MAX as u128) as u64
    }

    /// Exact `ceremonyCost`: `boundary_ceremony * (num_clusters - 1)`.
    pub(crate) fn ceremony_cost(&self, part: &[usize]) -> u64 {
        if part.is_empty() {
            return 0;
        }
        let mut distinct: Vec<usize> = part.to_vec();
        distinct.sort_unstable();
        distinct.dedup();
        let extra = distinct.len().saturating_sub(1) as u64;
        self.boundary_ceremony.saturating_mul(extra)
    }

    /// Total partitioning cost matching Lean `PartitionGraph.partitionCost`.
    pub(crate) fn partition_cost(&self, part: &[usize], reaches: &BitReachability) -> u64 {
        self.co_location_cost(part, reaches)
            .saturating_add(self.cut_cost(part))
            .saturating_add(self.ceremony_cost(part))
    }

    /// Exact trivial single-cluster `partitionCost` (all nodes in cluster 0).
    pub(crate) fn trivial_cost(&self) -> u64 {
        let n = self.ids.len();
        if n < 2 {
            return 0;
        }
        let reaches = self.compute_reachability();
        let trivial = vec![0usize; n];
        self.partition_cost(&trivial, &reaches)
    }

    /// Constructive witness search for `repartitionReduction`:
    /// finds a non-trivial partition `part` with `partitionCost(G, part) < partitionCost(G, trivialPart)`
    /// via exact-delta agglomerative merging + 1-node local refinement.
    pub(crate) fn find_improving_partition(&self) -> Option<PartitionOutcome> {
        let n = self.ids.len();
        if n < 2 {
            return None;
        }
        let reaches = self.compute_reachability();
        let trivial = vec![0usize; n];
        let trivial_cost = self.partition_cost(&trivial, &reaches);
        if trivial_cost <= self.boundary_ceremony {
            return None;
        }

        let mut part = self.agglomerative_merge(&reaches);
        self.refine_single_moves(&mut part, &reaches);

        let best_cost = self.partition_cost(&part, &reaches);
        if best_cost >= trivial_cost {
            return None;
        }

        let clusters = self.collect_clusters(&part);
        if clusters.len() < 2 {
            return None;
        }
        Some(PartitionOutcome {
            trivial_cost,
            best_cost,
            clusters,
        })
    }

    fn agglomerative_merge(&self, reaches: &BitReachability) -> Vec<usize> {
        let n = self.ids.len();
        let mut coloc = self.build_coloc_matrix(reaches);
        let mut cut = self.build_cut_matrix();
        let cer = self.boundary_ceremony as u128;

        let mut is_active = vec![true; n];
        let mut active: Vec<usize> = (0..n).collect();
        let mut version = vec![0u32; n];
        let mut members: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();
        let mut heap = init_merge_heap(n, &coloc, &cut, cer);

        while active.len() > 1 {
            let Some((keep, drop)) = pop_best_merge(&mut heap, &is_active, &version) else {
                break;
            };
            apply_cluster_merge(
                keep,
                drop,
                n,
                cer,
                &mut active,
                &mut is_active,
                &mut version,
                &mut members,
                &mut coloc,
                &mut cut,
                &mut heap,
            );
        }

        let mut part = vec![0usize; n];
        for (cid, group) in members.into_iter().enumerate() {
            for idx in group {
                part[idx] = cid;
            }
        }
        part
    }

    fn build_coloc_matrix(&self, reaches: &BitReachability) -> Vec<u128> {
        let n = self.ids.len();
        let mut mat = vec![0u128; n * n];
        for u in 0..n {
            for v in (u + 1)..n {
                if !reaches.reaches(u, v) && !reaches.reaches(v, u) {
                    let pair = (self.demand[u] as u128) * (self.exposure[v] as u128)
                        + (self.demand[v] as u128) * (self.exposure[u] as u128);
                    mat[u * n + v] = pair;
                    mat[v * n + u] = pair;
                }
            }
        }
        mat
    }

    fn build_cut_matrix(&self) -> Vec<u128> {
        let n = self.ids.len();
        let mut mat = vec![0u128; n * n];
        for &(u, v, w) in &self.edges {
            if u != v && u < n && v < n && w > 0 {
                mat[u * n + v] += w as u128;
                mat[v * n + u] += w as u128;
            }
        }
        mat
    }

    fn refine_single_moves(&self, part: &mut [usize], reaches: &BitReachability) {
        let n = part.len();
        if n > 100 {
            return;
        }
        let mut cur_cost = self.partition_cost(part, reaches);
        for _ in 0..6 {
            let mut improved = false;
            let mut distinct: Vec<usize> = part.to_vec();
            distinct.sort_unstable();
            distinct.dedup();
            if distinct.len() <= 1 {
                break;
            }
            for u in 0..n {
                let orig = part[u];
                let mut best_c = orig;
                for &cand in &distinct {
                    if cand == orig {
                        continue;
                    }
                    part[u] = cand;
                    let cost = self.partition_cost(part, reaches);
                    if cost < cur_cost {
                        cur_cost = cost;
                        best_c = cand;
                        improved = true;
                    }
                }
                part[u] = best_c;
            }
            if !improved {
                break;
            }
        }
    }

    fn collect_clusters(&self, part: &[usize]) -> Vec<PartitionCluster> {
        let mut grouped: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (i, &c) in part.iter().enumerate() {
            grouped.entry(c).or_default().push(i);
        }
        let mut clusters: Vec<PartitionCluster> = grouped
            .into_values()
            .map(|indices| {
                let total_exposure = indices.iter().map(|&i| self.exposure[i]).sum();
                PartitionCluster {
                    indices,
                    total_exposure,
                }
            })
            .collect();
        clusters.sort_by(|a, b| {
            b.total_exposure
                .cmp(&a.total_exposure)
                .then_with(|| b.indices.len().cmp(&a.indices.len()))
        });
        clusters
    }
}

type MergeHeapEntry = (u128, Reverse<usize>, Reverse<usize>, u32, u32);

fn push_merge_candidate(
    heap: &mut BinaryHeap<MergeHeapEntry>,
    a: usize,
    b: usize,
    coloc_ab: u128,
    cut_ab: u128,
    cer: u128,
    version: &[u32],
) {
    let saved = cut_ab + cer;
    if saved > coloc_ab {
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        heap.push((saved - coloc_ab, Reverse(lo), Reverse(hi), version[lo], version[hi]));
    }
}

fn init_merge_heap(
    n: usize,
    coloc: &[u128],
    cut: &[u128],
    cer: u128,
) -> BinaryHeap<MergeHeapEntry> {
    let zeros = vec![0u32; n];
    let mut heap = BinaryHeap::new();
    for u in 0..n {
        let row = u * n;
        for v in (u + 1)..n {
            push_merge_candidate(&mut heap, u, v, coloc[row + v], cut[row + v], cer, &zeros);
        }
    }
    heap
}

fn pop_best_merge(
    heap: &mut BinaryHeap<MergeHeapEntry>,
    is_active: &[bool],
    version: &[u32],
) -> Option<(usize, usize)> {
    while let Some((_, Reverse(a), Reverse(b), va, vb)) = heap.pop() {
        if is_active[a] && is_active[b] && version[a] == va && version[b] == vb {
            return Some((a, b));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn apply_cluster_merge(
    keep: usize,
    drop: usize,
    n: usize,
    cer: u128,
    active: &mut Vec<usize>,
    is_active: &mut [bool],
    version: &mut [u32],
    members: &mut [Vec<usize>],
    coloc: &mut [u128],
    cut: &mut [u128],
    heap: &mut BinaryHeap<MergeHeapEntry>,
) {
    is_active[drop] = false;
    active.retain(|&c| c != drop);
    version[keep] = version[keep].wrapping_add(1);
    let moved = std::mem::take(&mut members[drop]);
    members[keep].extend(moved);

    for &other in active.iter() {
        if other == keep {
            continue;
        }
        let added_coloc = coloc[other * n + drop];
        let added_cut = cut[other * n + drop];
        coloc[keep * n + other] += added_coloc;
        coloc[other * n + keep] = coloc[keep * n + other];
        cut[keep * n + other] += added_cut;
        cut[other * n + keep] = cut[keep * n + other];
        push_merge_candidate(
            heap,
            keep,
            other,
            coloc[keep * n + other],
            cut[keep * n + other],
            cer,
            version,
        );
    }
}
