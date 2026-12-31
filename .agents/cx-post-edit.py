#!/usr/bin/env python3
"""Antigravity PostToolUse hook for ComplexityGuard (`cx`).

Runs cached `cx analyze --json` after edit/write tool calls on supported source
files and reports unwaived local findings for the edited file only.
Outputs `{}` (untouched tool result) whenever the edit is clean or skipped.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

CODE_EXTS = {".ts", ".tsx", ".rs", ".py", ".go"}
LOCAL_KINDS = {
    "high_cognitive",
    "high_cyclomatic",
    "mixed_responsibility_module",
    "dead_symbol",
    "shallow_port",
    "pass_through_reexport",
    "over_fragmented_module",
    "misplaced_module",
    "retired_flag",
}


def find_cx_root(file_path: Path) -> Path | None:
    for parent in [file_path.parent, *file_path.parents]:
        cfg = parent / ".complexity"
        if (cfg / "policy.yaml").is_file() or (cfg / "spec.yaml").is_file():
            return parent
    return None


def find_cx_bin(cx_root: Path) -> str | None:
    for candidate in [
        shutil.which("cx"),
        str(Path.home() / ".local" / "bin" / "cx"),
        str(cx_root / "target" / "release" / "cx"),
        str(cx_root / "target" / "debug" / "cx"),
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

    cx_root = find_cx_root(file_path)
    if not cx_root:
        print("{}")
        return

    cx_bin = find_cx_bin(cx_root)
    if not cx_bin:
        print("{}")
        return

    try:
        rel = file_path.relative_to(cx_root.resolve()).as_posix()
    except ValueError:
        print("{}")
        return

    proc = subprocess.run(
        [cx_bin, "analyze", str(cx_root), "--json"],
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
        and (f.get("node_id") == rel or str(f.get("node_id", "")).startswith(f"{rel}::"))
    ]
    if not matched:
        print("{}")
        return

    lines = [f"Edit succeeded ({rel}). ComplexityGuard flagged local issues:"]
    for f in matched[:8]:
        lines.append(f"- [{f['kind']}] {f['reason']}")
    if len(matched) > 8:
        lines.append(f"...and {len(matched) - 8} more (run `cx analyze` for full report).")
    print(json.dumps({"overwriteResult": "\n".join(lines)}))


if __name__ == "__main__":
    main()
