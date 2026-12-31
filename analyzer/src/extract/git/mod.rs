use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use tempfile::TempDir;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GitSignals {
    /// Number of recent commits touching each relative file path.
    pub churn: BTreeMap<String, u64>,
    /// Number of commits touching both `(a, b)` together (stored with `a < b`).
    pub cochanges: BTreeMap<(String, String), u64>,
}

/// Materialized directory snapshot for `cx diff` (either a live directory or an exported Git ref).
pub struct DiffSnapshot {
    pub path: PathBuf,
    pub git_repo_root: PathBuf,
    pub git_ref: Option<String>,
    _temp: Option<TempDir>,
}

/// Resolve `(base, head)` arguments for `cx diff` / MCP `diff_paths`.
/// Supports:
/// * Two existing filesystem directories (`cx diff /a /b`).
/// * A Git ref vs. working tree (`cx diff master` or `cx diff master /path/to/repo`).
/// * A Git range (`cx diff master..HEAD`) or two Git refs (`cx diff master HEAD`).
pub fn resolve_diff_pair(
    base: &str,
    head: Option<&str>,
    repo_fallback: &Path,
) -> Result<(DiffSnapshot, DiffSnapshot)> {
    if head.is_none() {
        if let Some((b_ref, h_ref)) = base.split_once("..") {
            let b_ref = b_ref.trim();
            let h_ref = if h_ref.trim().is_empty() {
                "HEAD"
            } else {
                h_ref.trim()
            };
            let base_snap = export_git_ref_snapshot(repo_fallback, b_ref)?;
            let head_snap = export_git_ref_snapshot(repo_fallback, h_ref)?;
            return Ok((base_snap, head_snap));
        }
    }

    let base_is_dir = Path::new(base).is_dir();
    let head_is_dir = head.is_some_and(|h| Path::new(h).is_dir());

    if base_is_dir && head_is_dir {
        let bp = PathBuf::from(base);
        let hp = PathBuf::from(head.unwrap());
        return Ok((live_snapshot(bp), live_snapshot(hp)));
    }

    let git_repo = if head_is_dir {
        Path::new(head.unwrap())
    } else if base_is_dir {
        Path::new(base)
    } else {
        repo_fallback
    };

    let base_snap = if base_is_dir {
        live_snapshot(PathBuf::from(base))
    } else {
        export_git_ref_snapshot(git_repo, base)?
    };
    let head_snap = match head {
        None => live_snapshot(git_repo.to_path_buf()),
        Some(h) if Path::new(h).is_dir() => live_snapshot(PathBuf::from(h)),
        Some(h) => export_git_ref_snapshot(git_repo, h)?,
    };
    Ok((base_snap, head_snap))
}

fn live_snapshot(path: PathBuf) -> DiffSnapshot {
    DiffSnapshot {
        git_repo_root: path.clone(),
        path,
        git_ref: None,
        _temp: None,
    }
}

fn export_git_ref_snapshot(repo_root: &Path, git_ref: &str) -> Result<DiffSnapshot> {
    let verify = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "--verify", &format!("{git_ref}^{{commit}}")])
        .output()
        .with_context(|| format!("failed to invoke git for ref '{git_ref}'"))?;
    if !verify.status.success() {
        bail!(
            "'{git_ref}' is neither an existing directory nor a valid git ref in {}",
            repo_root.display()
        );
    }

    let prefix_out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "--show-prefix"])
        .output()
        .context("failed to determine git subdirectory prefix")?;
    let prefix = String::from_utf8_lossy(&prefix_out.stdout)
        .trim()
        .trim_end_matches('/')
        .to_string();

    let temp = TempDir::new().context("failed to create temp directory for git diff snapshot")?;
    let mut archive_cmd = Command::new("git");
    archive_cmd
        .arg("-C")
        .arg(repo_root)
        .args(["archive", "--format=tar", git_ref]);
    if !prefix.is_empty() {
        archive_cmd.arg(&prefix);
    }
    let mut archive = archive_cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("failed to spawn git archive for '{git_ref}'"))?;
    let archive_stdout = archive
        .stdout
        .take()
        .ok_or_else(|| anyhow::anyhow!("missing stdout from git archive"))?;

    let tar_status = Command::new("tar")
        .args(["-xf", "-", "-C"])
        .arg(temp.path())
        .stdin(archive_stdout)
        .status()
        .context("failed to extract git archive via tar")?;
    let archive_out = archive.wait_with_output()?;
    if !archive_out.status.success() || !tar_status.success() {
        let stderr = String::from_utf8_lossy(&archive_out.stderr);
        bail!("git archive for '{git_ref}' failed: {}", stderr.trim());
    }

    let snap_path = if prefix.is_empty() {
        temp.path().to_path_buf()
    } else {
        temp.path().join(&prefix)
    };
    Ok(DiffSnapshot {
        path: snap_path,
        git_repo_root: repo_root.to_path_buf(),
        git_ref: Some(git_ref.to_string()),
        _temp: Some(temp),
    })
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
        Self::collect_at_ref(repo_root, None, max_commits)
    }

    /// Extract churn and co-change signals from git history as of `git_ref` (or `HEAD` when `None`).
    pub fn collect_at_ref(
        repo_root: &Path,
        git_ref: Option<&str>,
        max_commits: usize,
    ) -> Self {
        let mut cmd = Command::new("git");
        cmd.arg("-C").arg(repo_root).arg("log");
        if let Some(r) = git_ref {
            cmd.arg(r);
        }
        let output = cmd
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
