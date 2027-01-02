use crate::ir::report::AxisWeights;
pub use guard_policy::{
    AcceptedWaiver, DeferredBundle, DeferredPriority, EffectiveWaivers, is_date_expired,
    parse_iso_date, today_iso_date,
};
use guard_policy::GovernanceState;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

pub const POLICY_FILE: &str = "policy.yaml";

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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_test_cognitive: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_test_cyclomatic: Option<u64>,
    #[serde(default)]
    pub axis_weights: AxisWeights,
    #[serde(default)]
    pub accepted: Vec<AcceptedWaiver>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub deferred: Vec<DeferredBundle>,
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
        let mut gov = self.take_governance();
        gov.upsert_waiver(waiver);
        self.restore_governance(gov);
    }

    pub fn upsert_deferred(&mut self, bundle: DeferredBundle) {
        let mut gov = self.take_governance();
        gov.upsert_deferred(bundle);
        self.restore_governance(gov);
    }

    pub fn prune_resolved(&mut self, live_finding_ids: &HashSet<&str>) -> (usize, usize) {
        let mut gov = self.take_governance();
        let res = gov.prune_resolved(live_finding_ids);
        self.restore_governance(gov);
        res
    }

    pub fn resolve_effective_waivers<'a>(
        &'a self,
        as_of: &str,
        focus_bundle: Option<&str>,
    ) -> EffectiveWaivers<'a> {
        let permanent_active: HashSet<&'a str> = self
            .accepted
            .iter()
            .filter(|w| !is_date_expired(w.expires.as_deref(), as_of))
            .map(|w| w.id.as_str())
            .collect();

        let mut deferred_active = std::collections::HashMap::new();
        let mut expired_bundles = Vec::new();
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

    fn take_governance(&mut self) -> GovernanceState {
        GovernanceState {
            allowance: self.allowance,
            accepted: std::mem::take(&mut self.accepted),
            deferred: std::mem::take(&mut self.deferred),
        }
    }

    fn restore_governance(&mut self, gov: GovernanceState) {
        self.allowance = gov.allowance;
        self.accepted = gov.accepted;
        self.deferred = gov.deferred;
    }
}
