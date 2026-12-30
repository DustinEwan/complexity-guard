use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::path::Path;
use std::process::Command;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GitSignals {
    /// Number of recent commits touching each relative file path.
    pub churn: BTreeMap<String, u64>,
    /// Number of commits touching both `(a, b)` together (stored with `a < b`).
    pub cochanges: BTreeMap<(String, String), u64>,
}

/// Return the current `HEAD` commit SHA if `repo_root` is inside a git repository.
pub fn git_head_sha(repo_root: &Path) -> Option<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let sha = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if sha.is_empty() { None } else { Some(sha) }
}

impl GitSignals {
    /// Extract churn and co-change signals from git history. Gracefully returns empty
    /// signals if `repo_root` is not a git repo or has no commits yet.
    pub fn collect(repo_root: &Path, max_commits: usize) -> Self {
        let output = Command::new("git")
            .arg("-C")
            .arg(repo_root)
            .arg("log")
            .arg("--name-only")
            .arg("--format=COMMIT:%H")
            .arg("-n")
            .arg(max_commits.to_string())
            .output();

        let Ok(out) = output else {
            return Self::default();
        };
        if !out.status.success() {
            return Self::default();
        }

        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut signals = Self::default();
        let mut current_files: Vec<String> = Vec::new();

        let flush = |files: &mut Vec<String>, sig: &mut GitSignals| {
            let unique: Vec<String> = files
                .drain(..)
                .collect::<HashSet<_>>()
                .into_iter()
                .collect();
            for f in &unique {
                *sig.churn.entry(f.clone()).or_insert(0) += 1;
            }
            // Skip huge bulk commits (>30 files) so formatting/renames don't poison co-change.
            if unique.len() <= 30 {
                for i in 0..unique.len() {
                    for j in (i + 1)..unique.len() {
                        let pair = if unique[i] < unique[j] {
                            (unique[i].clone(), unique[j].clone())
                        } else {
                            (unique[j].clone(), unique[i].clone())
                        };
                        *sig.cochanges.entry(pair).or_insert(0) += 1;
                    }
                }
            }
        };

        for line in stdout.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("COMMIT:") {
                flush(&mut current_files, &mut signals);
            } else if !trimmed.is_empty() {
                current_files.push(trimmed.replace('\\', "/"));
            }
        }
        flush(&mut current_files, &mut signals);
        signals
    }

    /// Normalize raw commit count into an integer volatility weight (capped cleanly).
    pub fn volatility_for(&self, rel_path: &str) -> u64 {
        let count = self.churn.get(rel_path).copied().unwrap_or(0);
        // Single initial commit = 0 volatility; repeated churn scales volatility.
        count.saturating_sub(1).min(20)
    }

    /// Returns true if `node` co-changes with any of its dependencies `dep` in at least
    /// 2 commits and at least 50% of `node`'s commits (empirical leaky abstraction!).
    pub fn is_leaky(&self, node: &str, deps: &[String]) -> bool {
        let node_churn = self.churn.get(node).copied().unwrap_or(0);
        if node_churn < 2 {
            return false;
        }
        for dep in deps {
            let pair = if node < dep.as_str() {
                (node.to_string(), dep.clone())
            } else {
                (dep.clone(), node.to_string())
            };
            let co = self.cochanges.get(&pair).copied().unwrap_or(0);
            if co >= 2 && co * 2 >= node_churn {
                return true;
            }
        }
        false
    }
}
