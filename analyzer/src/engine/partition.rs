use std::collections::{BTreeMap, HashMap, VecDeque};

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
    /// Transitive reachability matrix `reaches[u][v]` along directed edges in `self.edges`.
    fn compute_reachability(&self) -> Vec<Vec<bool>> {
        let n = self.ids.len();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(u, v, _) in &self.edges {
            if u != v && u < n && v < n {
                adj[u].push(v);
            }
        }
        let mut reaches = vec![vec![false; n]; n];
        for start in 0..n {
            reaches[start][start] = true;
            let mut q = VecDeque::from([start]);
            while let Some(u) = q.pop_front() {
                for &v in &adj[u] {
                    if !reaches[start][v] {
                        reaches[start][v] = true;
                        q.push_back(v);
                    }
                }
            }
        }
        reaches
    }

    /// Exact `coLocationCost` matching Lean `PartitionGraph.coLocationCost`:
    /// sums `demand[u] * exposure[v]` over distinct same-cluster unrelated pairs `(u, v)`.
    pub(crate) fn co_location_cost(&self, part: &[usize], reaches: &[Vec<bool>]) -> u64 {
        let n = self.ids.len();
        let mut total: u128 = 0;
        for u in 0..n {
            let du = self.demand[u] as u128;
            if du == 0 {
                continue;
            }
            for v in 0..n {
                if u != v && part[u] == part[v] && !reaches[u][v] && !reaches[v][u] {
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
    pub(crate) fn partition_cost(&self, part: &[usize], reaches: &[Vec<bool>]) -> u64 {
        self.co_location_cost(part, reaches)
            .saturating_add(self.cut_cost(part))
            .saturating_add(self.ceremony_cost(part))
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

    fn agglomerative_merge(&self, reaches: &[Vec<bool>]) -> Vec<usize> {
        let n = self.ids.len();
        let mut active: Vec<usize> = (0..n).collect();
        let mut part: Vec<usize> = (0..n).collect();
        let mut coloc_between = self.build_undirected_coloc_table(reaches);
        let mut cut_between = self.build_undirected_cut_table();
        let cer = self.boundary_ceremony as u128;

        while active.len() > 1 {
            let Some((best_a, best_b)) =
                find_best_merge(&active, &coloc_between, &cut_between, cer)
            else {
                break;
            };
            merge_clusters(
                best_a,
                best_b,
                &mut active,
                &mut part,
                &mut coloc_between,
                &mut cut_between,
            );
        }
        part
    }

    fn build_undirected_coloc_table(&self, reaches: &[Vec<bool>]) -> HashMap<(usize, usize), u128> {
        let n = self.ids.len();
        let mut table: HashMap<(usize, usize), u128> = HashMap::new();
        for u in 0..n {
            for v in (u + 1)..n {
                if !reaches[u][v] && !reaches[v][u] {
                    let pair = (self.demand[u] as u128) * (self.exposure[v] as u128)
                        + (self.demand[v] as u128) * (self.exposure[u] as u128);
                    if pair > 0 {
                        table.insert((u, v), pair);
                    }
                }
            }
        }
        table
    }

    fn build_undirected_cut_table(&self) -> HashMap<(usize, usize), u128> {
        let mut table: HashMap<(usize, usize), u128> = HashMap::new();
        for &(u, v, w) in &self.edges {
            if u != v && w > 0 {
                let key = if u < v { (u, v) } else { (v, u) };
                *table.entry(key).or_insert(0) += w as u128;
            }
        }
        table
    }

    fn refine_single_moves(&self, part: &mut [usize], reaches: &[Vec<bool>]) {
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

/// Exact merge delta:
/// `Δ(A, B) = coloc_between(A, B) - (cut_between(A, B) + boundary_ceremony)`.
/// Returns the pair `(a, b)` with the most negative delta (strictly `< 0`).
fn find_best_merge(
    active: &[usize],
    coloc_between: &HashMap<(usize, usize), u128>,
    cut_between: &HashMap<(usize, usize), u128>,
    cer: u128,
) -> Option<(usize, usize)> {
    let mut best_gain: u128 = 0;
    let mut best_pair: Option<(usize, usize)> = None;

    for i in 0..active.len() {
        let a = active[i];
        for &b in &active[i + 1..] {
            let key = if a < b { (a, b) } else { (b, a) };
            let cut_ab = cut_between.get(&key).copied().unwrap_or(0);
            let coloc_ab = coloc_between.get(&key).copied().unwrap_or(0);
            let saved = cut_ab + cer;
            if saved > coloc_ab {
                let gain = saved - coloc_ab;
                if gain > best_gain {
                    best_gain = gain;
                    best_pair = Some((a, b));
                }
            }
        }
    }
    best_pair
}

fn merge_clusters(
    keep: usize,
    drop: usize,
    active: &mut Vec<usize>,
    part: &mut [usize],
    coloc_between: &mut HashMap<(usize, usize), u128>,
    cut_between: &mut HashMap<(usize, usize), u128>,
) {
    for p in part.iter_mut() {
        if *p == drop {
            *p = keep;
        }
    }
    active.retain(|&c| c != drop);

    let key_kd = if keep < drop { (keep, drop) } else { (drop, keep) };
    coloc_between.remove(&key_kd);
    cut_between.remove(&key_kd);

    for &other in active.iter() {
        if other == keep {
            continue;
        }
        let key_od = if other < drop { (other, drop) } else { (drop, other) };
        let key_ok = if other < keep { (other, keep) } else { (keep, other) };
        if let Some(w) = coloc_between.remove(&key_od) {
            *coloc_between.entry(key_ok).or_insert(0) += w;
        }
        if let Some(w) = cut_between.remove(&key_od) {
            *cut_between.entry(key_ok).or_insert(0) += w;
        }
    }
}
