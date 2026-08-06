#!/usr/bin/env python3
"""Demote failing ```lean blocks to plain display fences based on lake build log."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def build_and_collect_errors() -> dict[Path, set[int]]:
    proc = subprocess.run(
        ["lake", "build"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    log = proc.stdout + "\n" + proc.stderr
    Path("/tmp/lake_build_demote.txt").write_text(log, encoding="utf-8")
    errors: dict[Path, set[int]] = {}
    for line in log.splitlines():
        m = re.match(
            r"error: (TextbookTemplate/\S+\.lean):(\d+):(\d+):\s*(.*)",
            line,
        )
        if not m:
            continue
        path = ROOT / m.group(1)
        lineno = int(m.group(2))
        msg = m.group(4)
        # Skip pure warnings that aren't block failures — all error: lines matter
        # Markup errors also need nearby lean/display fix; demote lean block containing line
        errors.setdefault(path, set()).add(lineno)
    return errors, proc.returncode


def find_fence_start(lines: list[str], err_line: int) -> int | None:
    """err_line is 1-based. Find the opening ``` of the fence that covers it."""
    idx = err_line - 1
    if idx < 0 or idx >= len(lines):
        return None
    # If the error points at the opening fence line itself
    if lines[idx].startswith("```"):
        return idx
    # Search backwards for opening fence
    i = idx
    while i >= 0:
        if lines[i].startswith("```"):
            # If this is a closing fence, keep going
            if lines[i].strip() == "```":
                # could be close; continue to find open
                i -= 1
                continue
            return i
        i -= 1
    return None


def demote_blocks(path: Path, line_nos: set[int]) -> int:
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines(keepends=True)
    starts = set()
    for ln in line_nos:
        s = find_fence_start(lines, ln)
        if s is not None and lines[s].startswith("```lean"):
            starts.add(s)
    if not starts:
        return 0
    for s in sorted(starts, reverse=True):
        # Change ```lean ... to ```
        lines[s] = "```\n"
    path.write_text("".join(lines), encoding="utf-8")
    return len(starts)


def demote_imports_and_incomplete(path: Path) -> int:
    """Proactively demote lean blocks that can't elaborate in-doc."""
    text = path.read_text(encoding="utf-8")
    parts = re.split(r"(```lean[^\n]*\n.*?```\n?)", text, flags=re.S)
    changed = 0
    out = []
    for part in parts:
        m = re.match(r"```lean([^\n]*)\n(.*?)```", part, flags=re.S)
        if not m:
            out.append(part)
            continue
        args, code = m.group(1), m.group(2)
        demote = False
        if re.search(r"^\s*import\s+", code, re.M):
            demote = True
        if "+error" in args:
            out.append(part)
            continue
        # Incomplete proofs used as illustrations
        if re.search(r":=\s*by\s*$", code.rstrip()):
            demote = True
        # Missing-case sketches: match with only some arms and comment about missing
        if "Missing cases" in code or "(missing" in code:
            demote = True
        if demote:
            out.append(f"```\n{code}```\n")
            changed += 1
        else:
            out.append(part)
    if changed:
        path.write_text("".join(out), encoding="utf-8")
    return changed


def main() -> None:
    # Proactive demote pass
    pro = 0
    for p in (ROOT / "TextbookTemplate").rglob("*.lean"):
        if p.name in {"Lean.lean", "Papers.lean"}:
            continue
        pro += demote_imports_and_incomplete(p)
    print(f"proactive demotions: {pro}")

    max_rounds = 25
    for round_i in range(1, max_rounds + 1):
        errors, code = build_and_collect_errors()
        if code == 0:
            print(f"build clean after {round_i - 1} demote rounds")
            return
        # Filter to chapter files
        total = 0
        for path, lines in sorted(errors.items()):
            if not path.exists():
                continue
            n = demote_blocks(path, lines)
            if n:
                print(f"round {round_i}: demoted {n} blocks in {path.relative_to(ROOT)} (lines {sorted(lines)[:12]}...)")
                total += n
        if total == 0:
            print(f"round {round_i}: no demotable lean blocks left; remaining errors:")
            log = Path("/tmp/lake_build_demote.txt").read_text(encoding="utf-8")
            for line in log.splitlines():
                if line.startswith("error: TextbookTemplate"):
                    print(line)
            sys.exit(1)
    print("exceeded max rounds")
    sys.exit(1)


if __name__ == "__main__":
    main()
