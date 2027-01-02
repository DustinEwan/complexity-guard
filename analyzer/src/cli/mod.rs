pub mod ci_format;
pub mod format;
pub mod triage_format;
pub mod update;

use anyhow::Result;
pub use guard_cli::SkillGuide;
use guard_cli::SkillBundle;
use std::path::{Path, PathBuf};

pub const SKILL_STUB_MD: &str = include_str!("../../../skills/cx/SKILL.md");

pub const SKILL_GUIDES: &[SkillGuide] = &[
    SkillGuide {
        name: "overview",
        description: "Core mental model, MCP/CLI quick reference, and day-to-day workflow",
        content: include_str!("../../../skills/cx/guides/overview.md"),
    },
    SkillGuide {
        name: "specs",
        description: "Schema & naming guide for .complexity/{spec,map,policy}.yaml, packs, and delegation",
        content: include_str!("../../../skills/cx/guides/specs.md"),
    },
    SkillGuide {
        name: "findings",
        description: "How to diagnose and fix every finding kind using explain-boundary and explain-cohesion",
        content: include_str!("../../../skills/cx/guides/findings.md"),
    },
    SkillGuide {
        name: "brownfield",
        description: "Step-by-step playbook for adopting cx and clearing debt on existing repositories",
        content: include_str!("../../../skills/cx/guides/brownfield.md"),
    },
];

pub const CX_SKILLS: SkillBundle = SkillBundle {
    skill_name: "cx",
    product_name: "ComplexityGuard",
    cli_name: "cx",
    stub_markdown: SKILL_STUB_MD,
    guides: SKILL_GUIDES,
};

pub fn find_guide(name: &str) -> Option<&'static SkillGuide> {
    CX_SKILLS.find_guide(name)
}

pub fn format_skill_list() -> String {
    CX_SKILLS.format_skill_list(env!("CARGO_PKG_VERSION"))
}

pub fn format_all_guides() -> String {
    CX_SKILLS.format_all_guides()
}

pub fn install_skill_stub(base_dir: &Path, global: bool) -> Result<PathBuf> {
    CX_SKILLS.install_skill_stub(base_dir, global)
}
