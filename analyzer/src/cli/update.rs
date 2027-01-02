use anyhow::Result;
use guard_cli::update as shared;
use std::path::Path;

pub use shared::{
    UpdateOutcome, extract_checksum_for_asset, is_newer_version, normalize_tag, parse_semver,
    parse_tag_from_release_url, sha256_hex, verify_archive_checksum,
};

pub const DEFAULT_RELEASE_REPO: &str = "DustinEwan/complexity-guard";
pub const CURRENT_VERSION: &str = env!("CARGO_PKG_VERSION");

const CX_TOOL: shared::UpdateToolConfig<'static> = shared::UpdateToolConfig {
    bin_name: "cx",
    crate_name: "code-complexity-analyzer",
    default_repo: DEFAULT_RELEASE_REPO,
    current_version: CURRENT_VERSION,
    skill_dir_name: "cx",
};

#[derive(Debug, Clone)]
pub struct UpdateOptions {
    pub check_only: bool,
    pub version: Option<String>,
    pub force: bool,
    pub no_skills: bool,
    pub from_source: bool,
    pub repo: String,
}

impl Default for UpdateOptions {
    fn default() -> Self {
        Self {
            check_only: false,
            version: None,
            force: false,
            no_skills: false,
            from_source: false,
            repo: DEFAULT_RELEASE_REPO.to_string(),
        }
    }
}

pub fn target_asset_name(os: &str, arch: &str) -> Result<String> {
    shared::target_asset_name(&CX_TOOL, os, arch)
}

pub fn install_binary_atomically(new_bin: &Path, target_exe: &Path) -> Result<()> {
    shared::install_binary_atomically(CX_TOOL.bin_name, new_bin, target_exe)
}

pub fn run_update(opts: &UpdateOptions) -> Result<UpdateOutcome> {
    shared::run_update(
        &CX_TOOL,
        &shared::UpdateOptions {
            check_only: opts.check_only,
            version: opts.version.clone(),
            force: opts.force,
            no_skills: opts.no_skills,
            from_source: opts.from_source,
            repo: Some(opts.repo.clone()),
        },
    )
}
