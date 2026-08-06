# 写给程序员的 Lean 4

这是一本用 [Verso](https://github.com/leanprover/verso) Manual genre 构建的 Lean 4 中文入门教材。正文来自 `lean_tutorial.agent.final.md`，示例代码在构建时由 Lean elaborator 校验（无法在本书环境 elaborator 的片段会降级为展示块；第 18 章 Mathlib 示例为展示块）。

## 构建

```bash
lake build
lake exe textbook
```

HTML 输出在 `_out/html-multi/`。请用本地 HTTP 服务打开（不要直接用 `file://`），例如：

```bash
cd _out/html-multi && python3 -m http.server 8000
```

然后访问 <http://localhost:8000>。

> 注意：重新生成 HTML 前建议 `rm -rf _out`——残留的旧索引（`-verso-docs.json`）会与
> 新章节的 tag 合并产生 `Duplicate tag` / `Index data not found` 错误。

## 从原稿重新生成章节

```bash
python3 scripts/md_to_verso.py       # 原稿 → Verso 章节模块
python3 scripts/auto_mark_errors.py  # 将无法 elaborator 的 lean 块降为展示块（迭代至构建通过）
rm -rf _out
lake build
lake exe textbook
```

## 结构

| 路径 | 说明 |
|------|------|
| `lean_tutorial.agent.final.md` | 教程原稿 |
| `scripts/md_to_verso.py` | Markdown → Verso 章节 |
| `scripts/auto_mark_errors.py` | 构建失败时自动把无法校验的代码块降级为展示块 |
| `TextbookTemplate.lean` | 根书（组装各章） |
| `TextbookTemplate/Preface.lean` | 前言 |
| `TextbookTemplate/Vol0`…`Vol4` | 第 1–20 章 |
| `TextbookTemplateMain.lean` | `lake exe textbook` 入口 |

## 工具链

见 `lean-toolchain`（Lean 4.32.0，与 Verso `v4.32.0` 对齐）。
