pub mod ci_format;
pub mod format;
pub mod triage_format;
pub mod update;

use anyhow::{Result, bail};
use std::fs;
use std::path::{Path, PathBuf};

pub const SKILL_STUB_MD: &str = include_str!("../../../skills/cx/SKILL.md");

pub struct SkillGuide {
    pub name: &'static str,
    pub summary: &'static str,
    pub content: &'static str,
}

pub const SKILL_GUIDES: &[SkillGuide] = &[
    SkillGuide {
        name: "overview",
        summary: "Core mental model, MCP/CLI quick reference, and day-to-day workflow",
        content: include_str!("../../../skills/cx/guides/overview.md"),
    },
    SkillGuide {
        name: "specs",
        summary: "Schema & naming guide for .complexity/{spec,map,policy}.yaml, packs, and delegation",
        content: include_str!("../../../skills/cx/guides/specs.md"),
    },
    SkillGuide {
        name: "findings",
        summary: "How to diagnose and fix every finding kind using explain-boundary and explain-cohesion",
        content: include_str!("../../../skills/cx/guides/findings.md"),
    },
    SkillGuide {
        name: "brownfield",
        summary: "Step-by-step playbook for adopting cx and clearing debt on existing repositories",
        content: include_str!("../../../skills/cx/guides/brownfield.md"),
    },
];

pub fn find_guide(name: &str) -> Option<&'static SkillGuide> {
    let needle = name.trim().to_ascii_lowercase();
    SKILL_GUIDES.iter().find(|g| g.name == needle)
}

pub fn format_skill_list() -> String {
    let mut out = format!(
        "Available ComplexityGuard guides (cx {}):\n",
        env!("CARGO_PKG_VERSION")
    );
    for g in SKILL_GUIDES {
        out.push_str(&format!("  {:<12} {}\n", g.name, g.summary));
    }
    out.push_str(
        "\nRun `cx skills <name>` to read a guide, `cx skills --all` for all guides, or `cx skills --install [--global]` to write the evergreen SKILL.md stub.",
    );
    out
}

pub fn format_all_guides() -> String {
    SKILL_GUIDES
        .iter()
        .map(|g| g.content.trim())
        .collect::<Vec<_>>()
        .join("\n\n---\n\n")
}

pub fn install_skill_stub(base_dir: &Path, global: bool) -> Result<PathBuf> {
    let target_dir = if global {
        let home = std::env::var_os("HOME")
            .or_else(|| std::env::var_os("USERPROFILE"))
            .map(PathBuf::from);
        let Some(home_dir) = home else {
            bail!("could not resolve HOME directory for --global skill install");
        };
        home_dir.join(".agents").join("skills").join("cx")
    } else {
        base_dir.join(".agents").join("skills").join("cx")
    };
    fs::create_dir_all(&target_dir)?;
    let skill_path = target_dir.join("SKILL.md");
    fs::write(&skill_path, SKILL_STUB_MD)?;
    Ok(skill_path)
}
