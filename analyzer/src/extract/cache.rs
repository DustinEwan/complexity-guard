use crate::extract::git::GitSignals;
use crate::extract::metrics::ExtractedModule;
use crate::ir::{AnalysisReport, ComplexityIr};
use guard_scan::FileStamp;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedFile {
    pub blake3_hex: String,
    pub module: ExtractedModule,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct RepoCache {
    pub saved_at_secs: i64,
    pub file_stamps: BTreeMap<String, FileStamp>,
    pub files: BTreeMap<String, CachedFile>,
    pub git_head: Option<String>,
    pub git_signals: GitSignals,
    pub composite_hash: Option<String>,
    pub analysis_hash: Option<String>,
    pub report_hash: Option<String>,
    pub ir: Option<ComplexityIr>,
    pub report: Option<AnalysisReport>,
}
