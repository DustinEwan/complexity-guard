#!/usr/bin/env python3
"""Antigravity PostToolUse hook for ArchGuard (`ax`).

Runs cached `ax analyze --format json` after edit/write tool calls on supported
source files and reports unwaived local architectural findings for the edited
file only. Outputs `{}` (untouched tool result) whenever the edit is clean or
skipped.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

CODE_EXTS = {
    ".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs",
    ".rs", ".py", ".go",
    ".c", ".h", ".cc", ".cpp", ".cxx", ".hh", ".hpp", ".hxx", ".cu", ".cuh", ".hip",
}
LOCAL_KINDS = {
    "forbidden_edge",
    "forbidden_capability",
    "runtime_cycle",
    "dangling_sidecar",
    "mismatched_sidecar_subject",
    "out_of_scope_sidecar_edge",
    "colocation_violation",
}


def find_ax_root(file_path: Path) -> Path | None:
    for parent in [file_path.parent, *file_path.parents]:
        cfg = parent / ".arch"
        if (cfg / "spec.yaml").is_file() or (cfg / "policy.yaml").is_file():
            return parent
    return None


def find_ax_bin(ax_root: Path) -> str | None:
    for candidate in [
        shutil.which("ax"),
        str(Path.home() / ".cargo" / "bin" / "ax"),
        str(Path.home() / ".local" / "bin" / "ax"),
        str(ax_root / "analyzer" / "target" / "release" / "ax"),
        str(ax_root / "analyzer" / "target" / "debug" / "ax"),
    ]:
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return None


def extract_edited_path(payload: dict) -> str | None:
    tool_call = payload.get("toolCall") or {}
    args = tool_call.get("args") or {}
    for key in ("Path", "TargetFile", "path", "file_path"):
        val = args.get(key)
        if isinstance(val, str) and val.strip():
            return val.strip()
    return None


def main() -> None:
    try:
        payload = json.load(sys.stdin)
    except Exception:
        print("{}")
        return

    if payload.get("error"):
        print("{}")
        return

    raw_path = extract_edited_path(payload)
    if not raw_path:
        print("{}")
        return

    cwd = Path(payload.get("cwd") or os.getcwd())
    file_path = Path(raw_path)
    if not file_path.is_absolute():
        file_path = cwd / file_path
    file_path = file_path.resolve()

    if file_path.suffix.lower() not in CODE_EXTS or not file_path.is_file():
        print("{}")
        return

    ax_root = find_ax_root(file_path)
    if not ax_root:
        print("{}")
        return

    ax_bin = find_ax_bin(ax_root)
    if not ax_bin:
        print("{}")
        return

    try:
        rel = file_path.relative_to(ax_root.resolve()).as_posix()
    except ValueError:
        print("{}")
        return

    proc = subprocess.run(
        [ax_bin, "analyze", str(ax_root), "--format", "json"],
        capture_output=True,
        text=True,
        timeout=12,
        check=False,
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        print("{}")
        return

    try:
        report = json.loads(proc.stdout)
    except Exception:
        print("{}")
        return

    matched = [
        f
        for f in report.get("findings", [])
        if not f.get("accepted", False)
        and f.get("kind") in LOCAL_KINDS
        and f.get("file") == rel
    ]
    if not matched:
        print("{}")
        return

    lines = [f"Edit succeeded ({rel}). ArchGuard flagged local architectural issues:"]
    for f in matched[:8]:
        lines.append(f"- [{f['kind']}] {f['message']}")
    if len(matched) > 8:
        lines.append(f"...and {len(matched) - 8} more (run `ax analyze` for full report).")
    print(json.dumps({"overwriteResult": "\n".join(lines)}))


if __name__ == "__main__":
    main()
