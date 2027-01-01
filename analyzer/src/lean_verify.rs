use crate::ir::{ComplexityIr, DirTopology};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanShallowPort {
    pub node_id: String,
    pub before_arch_cost: u64,
    pub after_arch_cost: u64,
    pub savings: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanProtectedPort {
    pub node_id: String,
    #[serde(default)]
    pub reason: Option<String>,
    #[serde(default)]
    pub current_arch_cost: Option<u64>,
    #[serde(default)]
    pub inlined_arch_cost: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDirColocation {
    pub dir: String,
    pub file_count: usize,
    pub trivial_colocation: u64,
}

/// Output emitted by the native Lean 4 verifier executable (`formal/.lake/build/bin/cx-verify`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanVerificationReport {
    pub verifier: String,
    pub node_count: usize,
    pub reachable_count: usize,
    pub total_code_weight: u64,
    pub verified_dead_weight: u64,
    pub verified_dead_nodes: Vec<String>,
    pub arch_cost: u64,
    pub verified_shallow_ports: Vec<LeanShallowPort>,
    pub verified_protected_ports: Vec<LeanProtectedPort>,
    #[serde(default)]
    pub verified_directory_colocations: Vec<LeanDirColocation>,
    #[serde(default)]
    pub verified_dir_topology: Vec<DirTopology>,
    #[serde(default)]
    pub test_node_count: usize,
    #[serde(default)]
    pub live_test_count: usize,
    #[serde(default)]
    pub verified_orphaned_tests: Vec<String>,
    #[serde(default)]
    pub verified_dead_test_modules: Vec<String>,
}

/// Locate the compiled Lean `cx-verify` binary via explicit override, `CX_VERIFIER_BIN`,
/// or standard monorepo paths (`formal/.lake/build/bin/cx-verify`).
pub fn find_verifier_bin(explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(p) = explicit {
        if p.exists() {
            return Ok(p.to_path_buf());
        }
        anyhow::bail!("specified Lean verifier binary not found: {}", p.display());
    }
    if let Ok(env_path) = std::env::var("CX_VERIFIER_BIN") {
        let p = PathBuf::from(&env_path);
        if p.exists() {
            return Ok(p);
        }
    }
    for rel in [
        "formal/.lake/build/bin/cx-verify",
        "../formal/.lake/build/bin/cx-verify",
    ] {
        let p = PathBuf::from(rel);
        if p.exists() {
            return Ok(p);
        }
    }
    anyhow::bail!(
        "Lean verifier binary `cx-verify` not found. Build it with `cd formal && lake build cx-verify` or set CX_VERIFIER_BIN."
    )
}

/// Pipe a `ComplexityIr` JSON document into the Lean-verified native binary `cx-verify`
/// and return the certified Lean verification report.
pub fn verify_ir_with_lean(
    ir: &ComplexityIr,
    verifier_bin: &Path,
) -> Result<LeanVerificationReport> {
    let payload = serde_json::to_vec(ir).context("failed to serialize ComplexityIr to JSON")?;

    let mut child = Command::new(verifier_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("failed to spawn Lean verifier {}", verifier_bin.display()))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(&payload)
            .context("failed to pipe IR JSON to cx-verify stdin")?;
    }

    let output = child
        .wait_with_output()
        .context("failed waiting for cx-verify")?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        anyhow::bail!("cx-verify exited with {}: {}", output.status, stderr.trim());
    }

    let report: LeanVerificationReport = serde_json::from_slice(&output.stdout)
        .context("failed to parse JSON output from cx-verify")?;
    Ok(report)
}
