use crate::config::CONFIG_DIR;
use crate::ir::AxisWeights;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

pub const POLICY_FILE: &str = "policy.yaml";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DeferredPriority {
    P0,
    P1,
    #[default]
    P2,
    P3,
}

impl fmt::Display for DeferredPriority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::P0 => write!(f, "p0"),
            Self::P1 => write!(f, "p1"),
            Self::P2 => write!(f, "p2"),
            Self::P3 => write!(f, "p3"),
        }
    }
}

impl DeferredPriority {
    pub fn parse(s: &str) -> Result<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "p0" => Ok(Self::P0),
            "p1" => Ok(Self::P1),
            "p2" => Ok(Self::P2),
            "p3" => Ok(Self::P3),
            other => anyhow::bail!("invalid priority '{other}' (expected p0, p1, p2, or p3)"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AcceptedWaiver {
    pub id: String,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub adr: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expires: Option<String>,
}

/// A named, prioritized, optionally expiring brownfield cleanup bundle storing frozen finding IDs
/// (`DeferredBundle` in `formal/CodeComplexity/Policy.lean`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeferredBundle {
    pub id: String,
    pub reason: String,
    #[serde(default)]
    pub priority: DeferredPriority,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expires: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default)]
    pub findings: Vec<String>,
}

/// Repo-local governance policy (`.complexity/policy.yaml`) mirroring `ScheduledPolicy`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComplexityPolicy {
    #[serde(default)]
    pub allowance: u64,
    #[serde(default = "default_max_cognitive")]
    pub max_cognitive: u64,
    #[serde(default = "default_max_cyclomatic")]
    pub max_cyclomatic: u64,
    /// Optional separate cognitive complexity cap for test files and co-located `#[cfg(test)]`
    /// symbols; inherits `max_cognitive` when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_test_cognitive: Option<u64>,
    /// Optional separate cyclomatic complexity cap for test files and co-located `#[cfg(test)]`
    /// symbols; inherits `max_cyclomatic` when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_test_cyclomatic: Option<u64>,
    #[serde(default)]
    pub axis_weights: AxisWeights,
    #[serde(default)]
    pub accepted: Vec<AcceptedWaiver>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub deferred: Vec<DeferredBundle>,
}

/// Resolved waiver/deferment sets evaluated on a specific ISO date (`as_of`) and optional focus bundle.
pub struct EffectiveWaivers<'a> {
    pub permanent_active: HashSet<&'a str>,
    pub deferred_active: HashMap<&'a str, &'a str>,
    pub expired_bundles: Vec<String>,
    pub all_active_ids: HashSet<&'a str>,
}

fn default_max_cognitive() -> u64 {
    20
}

fn default_max_cyclomatic() -> u64 {
    35
}

impl Default for ComplexityPolicy {
    fn default() -> Self {
        Self {
            allowance: 0,
            max_cognitive: default_max_cognitive(),
            max_cyclomatic: default_max_cyclomatic(),
            max_test_cognitive: None,
            max_test_cyclomatic: None,
            axis_weights: AxisWeights::default(),
            accepted: Vec::new(),
            deferred: Vec::new(),
        }
    }
}

impl ComplexityPolicy {
    pub fn effective_test_max_cognitive(&self) -> u64 {
        self.max_test_cognitive.unwrap_or(self.max_cognitive)
    }

    pub fn effective_test_max_cyclomatic(&self) -> u64 {
        self.max_test_cyclomatic.unwrap_or(self.max_cyclomatic)
    }

    pub fn accepted_ids(&self) -> HashSet<&str> {
        self.accepted.iter().map(|w| w.id.as_str()).collect()
    }

    pub fn upsert_waiver(&mut self, waiver: AcceptedWaiver) {
        if let Some(existing) = self.accepted.iter_mut().find(|w| w.id == waiver.id) {
            *existing = waiver;
        } else {
            self.accepted.push(waiver);
        }
    }

    pub fn upsert_deferred(&mut self, mut bundle: DeferredBundle) {
        bundle.findings.sort();
        bundle.findings.dedup();
        if let Some(existing) = self.deferred.iter_mut().find(|b| b.id == bundle.id) {
            *existing = bundle;
        } else {
            self.deferred.push(bundle);
        }
    }

    /// Prune already-resolved finding IDs from all `deferred` bundles and drop empty bundles.
    /// Returns `(pruned_finding_count, removed_empty_bundle_count)`.
    pub fn prune_resolved(&mut self, live_finding_ids: &HashSet<&str>) -> (usize, usize) {
        let mut pruned_ids = 0usize;
        let before_bundles = self.deferred.len();
        for b in &mut self.deferred {
            let before = b.findings.len();
            b.findings.retain(|id| live_finding_ids.contains(id.as_str()));
            pruned_ids += before - b.findings.len();
        }
        self.deferred.retain(|b| !b.findings.is_empty());
        let removed_bundles = before_bundles - self.deferred.len();
        (pruned_ids, removed_bundles)
    }

    /// Evaluate active permanent waivers and non-expired deferred bundles as of `as_of` (`YYYY-MM-DD`).
    /// When `focus_bundle` matches a deferred bundle ID, that bundle is excluded from `deferred_active`
    /// so its findings temporarily surface as actionable.
    pub fn resolve_effective_waivers<'a>(
        &'a self,
        as_of: &str,
        focus_bundle: Option<&str>,
    ) -> EffectiveWaivers<'a> {
        let mut permanent_active: HashSet<&'a str> = HashSet::new();
        for w in &self.accepted {
            if !is_date_expired(w.expires.as_deref(), as_of) {
                permanent_active.insert(w.id.as_str());
            }
        }

        let mut deferred_active: HashMap<&'a str, &'a str> = HashMap::new();
        let mut expired_bundles: Vec<String> = Vec::new();
        for b in &self.deferred {
            if is_date_expired(b.expires.as_deref(), as_of) {
                expired_bundles.push(b.id.clone());
                continue;
            }
            if focus_bundle.is_some_and(|f| f == b.id) {
                continue;
            }
            for fid in &b.findings {
                if !permanent_active.contains(fid.as_str()) {
                    deferred_active.entry(fid.as_str()).or_insert(b.id.as_str());
                }
            }
        }

        let mut all_active_ids = permanent_active.clone();
        all_active_ids.extend(deferred_active.keys().copied());

        EffectiveWaivers {
            permanent_active,
            deferred_active,
            expired_bundles,
            all_active_ids,
        }
    }
}

/// Current UTC date formatted as ISO `YYYY-MM-DD` (Howard Hinnant's civil-from-days algorithm).
pub fn today_iso_date() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let z = (secs / 86_400) as i64 + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    format!("{year:04}-{m:02}-{d:02}")
}

/// Validate strict `YYYY-MM-DD` ISO date string.
pub fn parse_iso_date(s: &str) -> Option<(i32, u32, u32)> {
    let mut parts = s.trim().split('-');
    let y: i32 = parts.next()?.parse().ok()?;
    let m: u32 = parts.next()?.parse().ok()?;
    let d: u32 = parts.next()?.parse().ok()?;
    if parts.next().is_some() || !(1..=12).contains(&m) || !(1..=31).contains(&d) {
        return None;
    }
    Some((y, m, d))
}

/// True iff `expires` is present and strictly earlier than `as_of` (`today > expires`).
pub fn is_date_expired(expires: Option<&str>, as_of: &str) -> bool {
    let Some(exp) = expires else {
        return false;
    };
    match (parse_iso_date(exp), parse_iso_date(as_of)) {
        (Some(e), Some(cur)) => cur > e,
        _ => false,
    }
}

pub fn policy_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(POLICY_FILE)
}

pub fn load_policy(repo_root: &Path) -> Result<ComplexityPolicy> {
    let path = policy_path(repo_root);
    if !path.exists() {
        return Ok(ComplexityPolicy::default());
    }
    let raw = fs::read_to_string(&path)
        .with_context(|| format!("failed to read policy file {}", path.display()))?;
    let mut policy: ComplexityPolicy = serde_yaml::from_str(&raw)
        .with_context(|| format!("failed to parse YAML policy {}", path.display()))?;
    policy.axis_weights.code = policy.axis_weights.code.max(1);
    policy.axis_weights.ops = policy.axis_weights.ops.max(1);
    policy.axis_weights.cognitive = policy.axis_weights.cognitive.max(1);
    policy.max_cognitive = policy.max_cognitive.max(1);
    policy.max_cyclomatic = policy.max_cyclomatic.max(1);
    if let Some(ref mut tc) = policy.max_test_cognitive {
        *tc = (*tc).max(1);
    }
    if let Some(ref mut ty) = policy.max_test_cyclomatic {
        *ty = (*ty).max(1);
    }
    validate_policy_dates(&policy, &path)?;
    Ok(policy)
}

fn validate_policy_dates(policy: &ComplexityPolicy, path: &Path) -> Result<()> {
    for w in &policy.accepted {
        if let Some(exp) = w.expires.as_deref() {
            if parse_iso_date(exp).is_none() {
                anyhow::bail!(
                    "invalid expires date '{exp}' on accepted waiver '{}' in {} (expected YYYY-MM-DD)",
                    w.id,
                    path.display()
                );
            }
        }
    }
    for b in &policy.deferred {
        if let Some(exp) = b.expires.as_deref() {
            if parse_iso_date(exp).is_none() {
                anyhow::bail!(
                    "invalid expires date '{exp}' on deferred bundle '{}' in {} (expected YYYY-MM-DD)",
                    b.id,
                    path.display()
                );
            }
        }
    }
    Ok(())
}

pub fn save_policy(repo_root: &Path, policy: &ComplexityPolicy) -> Result<PathBuf> {
    let path = policy_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let yaml = serde_yaml::to_string(policy)?;
    fs::write(&path, yaml)?;
    Ok(path)
}
