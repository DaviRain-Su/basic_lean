#!/usr/bin/env python3
"""Convert lean_tutorial.agent.final.md into Verso Manual chapter modules."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean_tutorial.agent.final.md"
OUT = ROOT / "TextbookTemplate"

CHAPTER_META = [
    ("Preface", None, "前言", "preface"),
    ("Vol0/Ch01", 1, "第1章 一门语言，三种身份：认识 Lean", "ch-01"),
    ("Vol0/Ch02", 2, "第2章 从零跑起来：环境安装与第一个程序", "ch-02"),
    ("Vol1/Ch03", 3, "第3章 值、函数与类型：函数式编程的地基", "ch-03"),
    ("Vol1/Ch04", 4, "第4章 结构体与归纳类型：给数据建模", "ch-04"),
    ("Vol1/Ch05", 5, "第5章 模式匹配与递归：函数式的心跳", "ch-05"),
    ("Vol1/Ch06", 6, "第6章 多态与类型类：一份代码，多种类型", "ch-06"),
    ("Vol1/Ch07", 7, "第7章 Functor、Applicative、Monad：驯服副作用", "ch-07"),
    ("Vol1/Ch08", 8, "第8章 IO：与真实世界对话", "ch-08"),
    ("Vol2/Ch09", 9, "第9章 命题即类型：证明是程序", "ch-09"),
    ("Vol2/Ch10", 10, "第10章 Tactic 证明：与 Lean 下指导棋", "ch-10"),
    ("Vol2/Ch11", 11, "第11章 逻辑积木：联结词与量词", "ch-11"),
    ("Vol2/Ch12", 12, "第12章 等式推理与数学归纳法", "ch-12"),
    ("Vol2/Ch13", 13, "第13章 自动化：让 Lean 替你搬砖", "ch-13"),
    ("Vol3/Ch14", 14, "第14章 从程序到规范：验证的思维转身", "ch-14"),
    ("Vol3/Ch15", 15, "第15章 实战一：列表操作与算术的验证", "ch-15"),
    ("Vol3/Ch16", 16, "第16章 实战二：验证一个排序算法", "ch-16"),
    ("Vol3/Ch17", 17, "第17章 依赖类型：让非法状态不可表示", "ch-17"),
    ("Vol3/Ch18", 18, "第18章 Mathlib 初探：站在巨人肩上", "ch-18"),
    ("Vol4/Ch19", 19, "第19章 进阶双翼：类型类深入与元编程一瞥", "ch-19"),
    ("Vol4/Ch20", 20, "第20章 去远方：项目组织、学习路线与社区", "ch-20"),
]

HEADER = """/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import TextbookTemplate.Meta.Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open TextbookTemplate

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

"""

DISPLAY_LANGS = {
    "bash", "sh", "shell", "zsh", "text", "toml", "json", "md",
    "markdown", "console", "output", "plaintext", "yaml", "yml",
}

# Names that conflict with Verso/Lean tooling when bound at root
RENAME_DEFS = {
    r"\bdef lean\b": "def leanStr",
    r"\babbrev lean\b": "abbrev leanStr",
}

# After renaming def lean → leanStr, also fix uses in same chapter blocks
RENAME_USES = [
    (r"\blean\b(?!\s*:)", "leanStr"),  # applied only inside blocks that had def lean
]


def split_chapters(text: str) -> dict[str, str]:
    lines = text.splitlines(keepends=True)
    starts: list[tuple[int, str]] = []
    for i, line in enumerate(lines):
        if line.startswith("# 前言"):
            starts.append((i, "Preface"))
        elif m := re.match(r"^## 第(\d+)章\s", line):
            n = int(m.group(1))
            key = next(k for k, num, *_ in CHAPTER_META if num == n)
            starts.append((i, key))

    chunks: dict[str, str] = {}
    for idx, (start, key) in enumerate(starts):
        end = starts[idx + 1][0] if idx + 1 < len(starts) else len(lines)
        body_lines = lines[start:end]
        content = "".join(body_lines[1:])
        content = re.sub(r"^# 第[〇零一二三四五六七八九十]+卷[^\n]*\n+", "", content, flags=re.M)
        chunks[key] = content.strip() + "\n"
    return chunks


def md_table_to_verso(table_text: str) -> str:
    rows = []
    for line in table_text.strip().splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if all(re.fullmatch(r":?-+:?", c or "") for c in cells):
            continue
        rows.append(cells)
    if not rows:
        return table_text
    out = [":::table +header"]
    for row in rows:
        out.append("*")
        for cell in row:
            cell = convert_inlines(cell)
            if not cell.strip():
                cell = "—"
            out.append(f"  * {cell}")
    out.append(":::")
    return "\n".join(out) + "\n"


def convert_inlines(s: str) -> str:
    s = re.sub(r"\*\*(.+?)\*\*", r"*\1*", s)
    return s


def fix_prose_markup(s: str) -> str:
    """Fix Verso-sensitive markup outside code fences."""
    s = re.sub(r"<details>\s*", "", s)
    s = re.sub(r"</details>\s*", "", s)
    s = re.sub(
        r"<summary>(.*?)</summary>",
        lambda m: "# " + convert_inlines(m.group(1).strip()) + "\n",
        s,
        flags=re.S,
    )
    # Fix before protecting spans — source has broken nested backticks here
    s = s.replace("`=、`≤`、`<`", "`=`、`≤`、`<`")
    s = s.replace("（[]）", "（`[]`）")
    s = s.replace("([])", "(`[]`)")

    # Protect inline code spans
    slots: list[str] = []

    def hold(m: re.Match) -> str:
        slots.append(m.group(0))
        return f"@@C{len(slots)-1}@@"

    s = re.sub(r"`[^`\n]+`", hold, s)
    # @[simp] attributes → code
    s = re.sub(r"(?<!\\)@\[(\w+)\]", r"`@[\1]`", s)
    # snake_case idents that would start emphasis
    s = re.sub(
        r"(?<![A-Za-z0-9`\\])([A-Za-z][A-Za-z0-9]*_[A-Za-z0-9_]+)(?![A-Za-z0-9`])",
        r"`\1`",
        s,
    )
    for i, code in enumerate(slots):
        s = s.replace(f"@@C{i}@@", code)
    return s


def looks_like_error_block(code: str, prev_context: str) -> bool:
    for line in code.splitlines():
        stripped = line.strip()
        if stripped.startswith("--"):
            continue
        if '#eval 1 + "hello"' in stripped:
            return True
        if re.search(r"2\s*\+\s*2\s*=\s*5\b", stripped):
            return True
        if stripped in {"sorry", ":= sorry"} or stripped.endswith(":= by") and "sorry" not in code:
            # incomplete tactic blocks shown mid-explanation often end with bare `by`
            pass
    # 破坏式练习：正文明确要求把代码写坏，代码块含 #eval，报错文本随后给出
    # （窗口取 200 字符，避免命中前一个练习的标题）
    if "#eval" in code and re.search(r"练习\s*\d+\s*（破坏式", prev_context[-200:]):
        return True
    if re.search(r":=\s*by\s*$", code.strip()) and "破坏" in prev_context[-300:]:
        return True
    if "制造一个类型错误" in prev_context[-500:] and "#eval" in code:
        return True
    return False


def looks_like_display_only(code: str, chapter_key: str, prev_context: str) -> bool:
    if chapter_key.endswith("Ch18"):
        return True
    if re.search(r"^\s*import\s+", code, re.M):
        return True
    if "import Mathlib" in code or "Mathlib." in code:
        return True
    # Shell-ish or lake commands mistakenly tagged lean
    if re.match(r"^\s*(lake|curl|wget|elan|git|cd|npm)\b", code):
        return True
    # Placeholder / ellipsis teaching fragments
    if "..." in code or "…" in code:
        return True
    # Obviously incomplete: ends with `by` or `:=` with no body
    stripped = code.strip()
    if re.search(r":=\s*by\s*$", stripped):
        return True
    if stripped.endswith("\nby") or stripped == "by":
        return True
    # Metaprogramming / quote syntax often needs special setup
    if "```" in code:  # nested fences
        return True
    return False


def sanitize_lean_code(code: str) -> tuple[str, bool]:
    """Return (code, renamed_lean)."""
    renamed = False
    if re.search(r"\bdef lean\b", code) or re.search(r"\babbrev lean\b", code):
        code = re.sub(r"\bdef lean\b", "def leanStr", code)
        code = re.sub(r"\babbrev lean\b", "abbrev leanStr", code)
        # Fix references to the string binding in this block
        code = re.sub(r"\blean\b", "leanStr", code)
        # Undo damage to words like leanStrStr — keep simple
        code = code.replace("leanStrStr", "leanStr")
        # Don't rename Lean the language in comments too aggressively:
        # we replaced ALL lean → leanStr including in comments "Lean". Restore common phrases.
        code = code.replace("leanStr 4", "Lean 4")
        code = code.replace("你好，leanStr", "你好，Lean")
        renamed = True
    return code, renamed


def convert_code_fence(
    lang: str,
    code: str,
    chapter_key: str,
    prev_context: str,
    counters: dict[str, int],
) -> str:
    lang = (lang or "").strip()
    lang_base = lang.split()[0] if lang else ""

    if lang_base in DISPLAY_LANGS or lang_base == "":
        return f"```\n{code}```\n"

    if lang_base != "lean":
        return f"```\n{code}```\n"

    code, _ = sanitize_lean_code(code)
    if code and not code.endswith("\n"):
        code += "\n"

    if looks_like_display_only(code, chapter_key, prev_context):
        return f"```\n{code}```\n"

    if looks_like_error_block(code, prev_context):
        # 教学错误块：不标 +error。Verso 编译 +error 块时，Lean 的 error
        # recovery 可能用 sorryAx 填充生成隐藏常量，存进 olean 后模块初始化
        # 时执行 lean_sorry 直接 panic（INTERNAL PANIC: executed 'sorry'）。
        # 转 display-only 最安全：正文已给出真实报错文本。
        return f"```\n{code}```\n"

    # 纯注释块（无实际命令）在 Verso 里会触发 parseCommand 的
    # "unexpected end of input"（Verso 逐条解析命令，注释不算命令），转 display-only。
    non_comment = [l for l in code.splitlines() if l.strip() and not l.strip().startswith("--")]
    if not non_comment:
        return f"```\n{code}```\n"

    # 教学占位块：正文说"先删掉 sorry 占位再写正式版"。占位若参与编译，会占掉名字、
    # 迫使正式版被改名，且 #eval 求值含 sorry 的定义会在构建时 panic。转 display-only。
    if any("sorry" in l for l in non_comment):
        return f"```\n{code}```\n"

    # Rename `def main` — never open nested namespaces (a failed command after
    # `namespace` would leave the elaborator stuck for the rest of the chapter).
    if re.search(r"^\s*def main\b", code, re.M):
        counters["main"] += 1
        code = re.sub(r"^(\s*)def main\b", rf"\1def mainEx{counters['main']}", code, flags=re.M)

    # Rename redeclared identifiers instead of nesting namespaces
    # (display-only blocks don't participate in compilation, so they don't
    # claim names — otherwise placeholder `sorry` blocks would force the real
    # definitions to be renamed).
    defined = re.findall(
        r"^\s*(?:def|theorem|lemma|inductive|structure|class|abbrev)\s+([A-Za-z_][\w']*)",
        code,
        re.M,
    )
    for name in defined:
        if name in counters["defined"]:
            counters["ns"] += 1
            new = f"{name}_v{counters['ns']}"
            code = re.sub(rf"\b{re.escape(name)}\b", new, code)
            counters["defined"].add(new)
        else:
            counters["defined"].add(name)

    return f"```lean\n{code}```\n"


def convert_body(md: str, chapter_key: str) -> str:
    fences: list[str] = []

    def fence_repl(m: re.Match) -> str:
        fences.append(m.group(0))
        return f"@@FENCE{len(fences)-1}@@"

    md_protected = re.sub(
        r"```([^\n]*)\n(.*?)```\n?",
        fence_repl,
        md,
        flags=re.S,
    )

    md_protected = re.sub(
        r"(?:^\|.+\|[ \t]*\n){2,}",
        lambda m: md_table_to_verso(m.group(0)),
        md_protected,
        flags=re.M,
    )

    def header_repl(m: re.Match) -> str:
        level = len(m.group(1))
        title = m.group(2).strip()
        # ### -> #, #### -> ##, ##### -> ###
        new_level = max(1, level - 2)
        return "#" * new_level + " " + convert_inlines(title) + "\n"

    md_protected = re.sub(r"^(#{2,6})\s+(.+)$", header_repl, md_protected, flags=re.M)

    lines = []
    for line in md_protected.splitlines(keepends=True):
        if line.startswith("@@FENCE"):
            lines.append(line)
        else:
            lines.append(fix_prose_markup(convert_inlines(line)))
    text = "".join(lines)

    counters: dict[str, object] = {
        "err": 0,
        "main": 0,
        "ns": 0,
        "defined": set(),
    }
    # chapter-scoped namespace opener so defs don't collide across includes? 
    # Each file is separate module — only intra-file collisions matter.

    result_parts: list[str] = []
    last = 0
    for m in re.finditer(r"@@FENCE(\d+)@@", text):
        result_parts.append(text[last:m.start()])
        prev_context = text[max(0, m.start() - 500) : m.start()]
        raw = fences[int(m.group(1))]
        fm = re.match(r"```([^\n]*)\n(.*?)```", raw, flags=re.S)
        if not fm:
            result_parts.append(raw)
        else:
            lang, code = fm.group(1), fm.group(2)
            result_parts.append(
                convert_code_fence(lang, code, chapter_key, prev_context, counters)  # type: ignore[arg-type]
            )
        last = m.end()
    result_parts.append(text[last:])

    body = "".join(result_parts)
    # Outdent fenced blocks that sit inside list items — Verso is strict about
    # continuation columns, and indented fences often break the list parser.
    body = re.sub(r"^[ \t]+(```)", r"\1", body, flags=re.M)

    # Explicit unique tags on every heading. Verso's default slugger turns CJK
    # into underscores, so untagged Chinese titles collide across the book.
    prefix = re.sub(r"[^A-Za-z0-9]+", "-", chapter_key).strip("-").lower()
    sec_i = 0

    def tag_header(m: re.Match) -> str:
        nonlocal sec_i
        sec_i += 1
        hashes, title = m.group(1), m.group(2)
        return f"{hashes} {title}\n%%%\ntag := \"{prefix}-s{sec_i}\"\n%%%\n"

    body = re.sub(r"^(#{1,6}) (.+)$", tag_header, body, flags=re.M)

    # Chapter namespace isolates declarations when the root imports every chapter.
    if chapter_key != "Preface" and "```lean" in body:
        ch_ns = "Ch" + re.sub(r"[^A-Za-z0-9]", "", chapter_key)
        body = (
            f"```lean\nnamespace {ch_ns}\n```\n\n"
            + body
            + f"\n```lean\nend {ch_ns}\n```\n"
        )
    return body


def module_name(rel: str) -> str:
    return "TextbookTemplate." + rel.replace("/", ".")


def write_chapter(rel: str, title: str, tag: str, body_md: str) -> Path:
    path = OUT / f"{rel}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    body = convert_body(body_md, rel)
    content = (
        HEADER
        + f'#doc (Manual) "{title}" =>\n\n'
        + "%%%\n"
        + f'tag := "{tag}"\n'
        + f'file := "{tag}"\n'  # readable, stable multi-page HTML dir name (avoids CJK slug)
        + "%%%\n\n"
        + body
    )
    path.write_text(content, encoding="utf-8")
    return path


def write_root() -> None:
    imports = "\n".join(f"import {module_name(rel)}" for rel, *_ in CHAPTER_META)
    includes = "\n".join(
        f"{{include 1 {module_name(rel)}}}" for rel, *_ in CHAPTER_META
    )
    content = f"""/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import TextbookTemplate.Meta.Lean
import TextbookTemplate.Papers

{imports}

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open TextbookTemplate

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "写给程序员的 Lean 4" =>

%%%
authors := ["Lean Tutorial Authors"]
%%%

这是一本写给普通程序员的 Lean 4 入门书。全书基于 Lean 4.32，用 Verso 构建；正文由教程原稿迁入，示例代码在构建时由 Lean elaborator 校验。

{includes}
"""
    (ROOT / "TextbookTemplate.lean").write_text(content, encoding="utf-8")


def main() -> None:
    text = SRC.read_text(encoding="utf-8")
    chunks = split_chapters(text)
    for rel, _num, title, tag in CHAPTER_META:
        body = chunks.get(rel)
        if body is None:
            raise SystemExit(f"Missing chunk for {rel}")
        path = write_chapter(rel, title, tag, body)
        print(f"wrote {path.relative_to(ROOT)} ({len(body)} chars md)")
    write_root()
    print("wrote TextbookTemplate.lean")
    nat = OUT / "Nat.lean"
    if nat.exists():
        nat.unlink()
        print("removed TextbookTemplate/Nat.lean")


if __name__ == "__main__":
    main()
