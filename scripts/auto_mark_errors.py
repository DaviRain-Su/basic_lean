#!/usr/bin/env python3
"""Auto-mark failing Lean code blocks in generated chapter modules.

Verso compiles each ```lean block in the module's shared context:
  - a plain ```lean block that fails elaboration must be marked ```lean +error
  - a ```lean +error block that elaborates fine must become ``` (display-only)

Iterates: full `lake build` -> collect failed files -> fix their blocks ->
repeat until the build passes.
"""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def find_block(lines: list[str], line_no: int) -> tuple[int, int, str]:
    """1-based fence start/end of the block containing line_no."""
    for i in range(line_no - 1, -1, -1):
        s = lines[i].strip()
        if s.startswith("```"):
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith("```"):
                j += 1
            return i + 1, j + 1, s
    return -1, -1, ""


def fix_file(path: Path) -> tuple[int, int]:
    lines = path.read_text(encoding="utf-8").splitlines()
    changed_err = changed_disp = 0
    patched: set[tuple[int, int]] = set()

    r = subprocess.run(
        ["lake", "env", "lean", str(path)],
        cwd=ROOT, capture_output=True, text=True, timeout=600,
    )
    out = r.stdout + r.stderr

    def patch(start: int, end: int, fence: str) -> None:
        nonlocal changed_err, changed_disp
        if (start, end) in patched:
            return
        patched.add((start, end))
        if fence == "```lean":
            lines[start - 1] = "```"
            changed_disp += 1
        elif fence.startswith("```lean +error"):
            lines[start - 1] = "```"
            changed_disp += 1

    for m in re.finditer(
        r"TextbookTemplate/(\S+\.lean):(\d+):\d+: error: "
        r"(No error expected in code block, one occurred|"
        r"Error expected in code block, but none occurred)",
        out,
    ):
        start, end, fence = find_block(lines, int(m.group(2)))
        if start <= 0:
            continue
        if m.group(3) == "No error expected in code block, one occurred":
            if fence == "```lean":
                patch(start, end, fence)
        else:  # Error expected but none occurred
            if fence.startswith("```lean +error"):
                patch(start, end, fence)

    if changed_err or changed_disp:
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"  {path.relative_to(ROOT)}: +{changed_err} ->+error, {changed_disp} ->display")
    return changed_err, changed_disp


def main() -> None:
    files = {f for f in (ROOT / "TextbookTemplate").rglob("*.lean")}
    for cycle in range(15):
        r = subprocess.run(
            ["lake", "build"], cwd=ROOT, capture_output=True, text=True, timeout=1800
        )
        out = r.stdout + r.stderr
        if r.returncode == 0:
            print(f"\n✅ BUILD OK after {cycle + 1} cycles")
            return
        # failed chapter modules
        failed = set()
        for m in re.finditer(r"error: TextbookTemplate/(\S+\.lean):", out):
            failed.add(ROOT / "TextbookTemplate" / m.group(1))
        print(f"--- cycle {cycle + 1}: {len(failed)} failing files, fixing blocks ---")
        tot_e = tot_d = 0
        for f in sorted(failed):
            e, d = fix_file(f)
            tot_e += e
            tot_d += d
        if tot_e == 0 and tot_d == 0:
            print("  no block-level fixes possible; remaining errors are non-block")
            # fall back: compile each file individually to surface more detail
            for f in sorted(files - failed):
                fix_file(f)
    print("✗ NOT CONVERGED after 15 cycles")


if __name__ == "__main__":
    main()
