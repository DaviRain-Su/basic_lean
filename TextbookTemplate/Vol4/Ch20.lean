/-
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

#doc (Manual) "第20章 去远方：项目组织、学习路线与社区" =>

%%%
tag := "ch-20"
file := "ch-20"
%%%

```lean
namespace ChVol4Ch20
```

第 8 章我们把猜数字游戏整个塞进了 `Main.lean`——一个文件装下一切，跑起来很开心。但那是玩具的特权。真实的项目会长大：纯逻辑、IO 交互、证明、测试各要各的位置；新来的协作者要看一眼目录就知道东西在哪。这一章先解决"代码往哪放"的问题，然后回答一个更长远的问题：这本书读完之后，路往哪走？

> *本章地图*
> - *前置章节*：全书的松散前置。如果你跳过了前面，只需要知道：第 8 章用 `lake new` 搭过一个项目，`lake build` 构建、`lake exe` 运行；`judge` 是猜数字游戏里比较猜测与答案的纯函数。
> - *你将学到*：lake 项目的标准布局、模块与 `import` 的规则、库与可执行目标怎么拆；软件验证、数学形式化、语言工具开发三条进阶路线各自的第一站；一份按"什么时候该翻它"组织的资源清单。
> - *预计阅读时间*：约 25 分钟。

# 20.1 组织真实项目
%%%
tag := "vol4-ch20-s1"
%%%



## 20.1.1 模块、import 与"库 + 可执行"的拆分
%%%
tag := "vol4-ch20-s2"
%%%



先回忆第 8 章建项目的那一刻：`lake new guess` 使用默认的 std 模板，生成的骨架是：

```
guess/
├── lakefile.toml        # 构建配置：依赖与 target 声明
├── lean-toolchain       # 单行文本，钉住 Lean 版本
├── Main.lean            # 可执行程序入口
├── Guess.lean           # 库根模块，通常只有几行 import
├── Guess/
│   └── Basic.lean       # 库代码（模块 Guess.Basic）
└── .github/workflows/   # 帮你配好的 CI
```

当时我们问都没问，直接把代码全贴进了 `Main.lean`。现在这个布局要派上用场了。看 `lakefile.toml` 里两个 target 的分工：

```
name = "guess"
defaultTargets = ["guess"]

[[lean_lib]]
name = "Guess"           # 库 target：可以被其他项目 require

[[lean_exe]]
name = "guess"           # 可执行 target
root = "Main"            # 入口模块是 Main.lean
```

`[[lean_lib]]` 声明的库是一份*可以被别人引用的资产*——别的项目（或你的下一个项目）在 `lakefile.toml` 里 `require` 它，就能 `import Guess`；`[[lean_exe]]` 声明的可执行程序则是*交付物*，`root = "Main"` 指明入口模块是 `Main.lean` 里的 `main`。把这两个 target 分开，是 Lean 工程里最值钱的一个习惯：exe 越薄越好，厚的东西都进库。原因很实际——可执行文件是终点，谁也复用不了它；库才是起点，能被测试、被证明、被下一个项目继承。

模块的规则一句话说清：*文件路径就是模块名*。`Guess/Basic.lean` 是模块 `Guess.Basic`，`import Guess.Basic` 引入它；根文件 `Guess.lean` 是模块 `Guess`，惯例上只做一件事——把库里的子模块挨个 import 一遍，给使用者一个"总入口"，写一行 `import Guess` 就拿到整个库。往库里加代码不需要改 `lakefile.toml`，往 `Guess/` 目录里放新文件、再在根文件里补一行 import 就行。

现在动手拆猜数字游戏。拆分的刀口，第 8 章其实已经画好了：`judge` 是纯函数，`readGuess` 和 `loop` 是 IO 交互。纯的部分进 `Guess/Basic.lean`：

```lean
/-- 纯函数：比较猜测与答案。核心决策不碰 IO，因此可以被测试、被证明。 -/
def judge (guess target : Nat) : String :=
  if guess < target then "小了！"
  else if guess > target then "大了！"
  else "中了！"

/-- 猜中时 judge 必定祝贺。程序与它的证明住在同一个库、同一个文件里。 -/
theorem judge_of_eq (guess target : Nat) (h : guess = target) :
    judge guess target = "中了！" := by
  subst h
  simp [judge]
```

注意第二段：第三卷学会的手艺在这里落地了——库里不只有程序，还有*关于程序的定理*，和程序住在同一个文件里。这正是"库"比"exe"多出来的一种住户：你没法给一个可执行文件配证明，但可以给库里的任何定义配。

IO 交互进 `Guess/Game.lean`，开头 import 纯逻辑：

```
import Guess.Basic

/-- 读一行输入，尝试解析成 Nat；解析失败返回 none -/
def readGuess : IO (Option Nat) := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  return (line.dropEndWhile Char.isWhitespace).toNat?

/-- 游戏主循环：剩 maxTries 次机会。partial 的理由见第 8 章。 -/
partial def loop (target maxTries : Nat) : IO Unit := do
  IO.println s!"还有 {maxTries} 次机会，请输入你的猜测："
  match ← readGuess with
  | none =>
    IO.println "这不是一个数字，请重来。"
    loop target maxTries
  | some guess =>
    IO.println (judge guess target)
    if guess == target then
      IO.println "恭喜，游戏结束！"
    else if maxTries == 1 then
      IO.println s!"机会用完，答案是 {target}。"
    else
      loop target (maxTries - 1)
```

根文件 `Guess.lean` 按惯例只做汇总：

```
-- 库根模块：只做 import，给使用者一个总入口。
-- 新加子模块时在这里补一行，import Guess 的用户就能直接用到。
import Guess.Basic
import Guess.Game
```

最后，`Main.lean` 薄成只剩入口：

```
import Guess

def main : IO Unit := do
  IO.println "我想好了一个 1 到 100 之间的数。"
  let target ← IO.rand 1 100
  loop target 7
```

`lakefile.toml` 一个字都不用改——`lean_exe` 的 `root` 还是 `Main`，`Main` 通过 `import Guess` 把整个库牵进来，构建时 lake 会顺着 import 链把 `Guess.Basic`、`Guess.Game` 都编译出来。`lake build && lake exe guess`，游戏照常能玩，但这一次它有了骨架：纯逻辑、交互、入口各占各位，而且库里躺着一条经过内核检查的性质。上面这套结构我们在 Lean 4.32.2 下实测构建通过。

这套"薄 exe + 厚库"的思路不是 Lean 独有——Rust 社区同样劝你把 `main.rs` 削薄、把逻辑挪进 lib。但 Lean 把理由加码了：进库的代码才有资格被证明。拆分不只是整洁，是把代码送进"可验证区"的入场手续。

# 20.2 学习路线图
%%%
tag := "vol4-ch20-s3"
%%%



## 20.2.1 三条进阶路线
%%%
tag := "vol4-ch20-s4"
%%%



第 1 章说 Lean 有三种身份，走到这里你会发现，它们恰好对应三条可以继续深造的路。三条路不分高下，出发点也不同：你想让代码更可信、想参与数学的协作、还是想动手造工具？

*路线一：软件验证——给程序开正确性证书。* 这是第三卷的自然延伸，目标读者是想把"证明"带回日常工作的程序员。下一步读什么：*Functional Programming in Lean*（FPiL）的后半部——依赖类型编程、monad transformer 这几章，本书只带你到了门口，FPiL 把门后面的房间都开放了；想加强证明手艺，翻 *Theorem Proving in Lean 4*（TPiL4）的策略与归纳类型章节。第一个项目：从你的工作里挑一个真实的小工具函数——解析、校验、状态转换那种——移植进 Lean，陈述一两条性质并证明。别贪大，一个五十行的函数配一条真定理，胜过五百行的空架子。毕业项目 1 就是干这个的。

*路线二：数学形式化——加入 Mathlib 的建设。* 这条路回馈的是另一种快乐：你证的引理会被全世界的数学项目复用。下一步读什么：先通关 *Natural Number Game*（浏览器直玩，关卡式，把第二卷的基本功练到条件反射），然后啃 *Mathematics in Lean*——它是"用 Lean 学一遍数学分析"的正课。做 Mathlib 贡献前，用 `lake new myproofs math` 模板建一个预配置好 Mathlib 依赖的项目（记得 `lake exe cache get` 下载预编译产物，否则从源码编译 Mathlib 要等很久），再读 Mathlib 文档站的贡献指南：命名规范、风格 lint、PR 流程都写在那里。第一个项目：从本科数学里挑一个你真正懂的定理，在 Mathlib 项目里证出来；熟悉了流程之后，去 mathlib4 仓库找标记为 good first issue 的工单认领一个。

*路线三：语言与工具开发——把 Lean 本身当成编程对象。* Lean 4 的编译器几乎全部用 Lean 自举而成，这意味着你可以用它自己的语言扩展它自己：写新的策略、新的 `#` 命令、新的语法。下一步读什么：TPiL4 的元编程章节打底，然后读社区维护的 *Metaprogramming in Lean 4*，它从 `Syntax`、`Elab` 一路讲到写 tactic，是目前最系统的材料；想看生产级代码，Lean 仓库的 `src/` 目录就是教材。第一个项目：写一个属于你自己的小命令，比如 `#find_simply` 这种按名字模糊搜索定义的工具，或者一个"展开定义再调用 `simp`"的自定义策略——规模不限，跑通就算入门。

三条路不是单选题。验证工程师会从元编程里借自动化，Mathlib 贡献者每天都在写策略——路是三条，地盘是一片。

## 20.2.2 资源清单：什么时候该翻它
%%%
tag := "vol4-ch20-s5"
%%%



- *官方文档站（docs.lean-lang.org）*：迷路时的总站。安装、参考手册、上面提到的所有官方教材都从这里分发。
- *live.lean-lang.org*：浏览器里的 Playground，还能 `import Mathlib`。灵感突现时验证一个想法，或在手机/平板上给人演示——但会话几分钟会重置，重要代码记得拷走。
- *Zulip 社区（leanprover.zulipchat.com）*：Lean 社区的大本营，提问、讨论、招聘都在这。新手去 `new members` 频道，社区文化出了名的友好——但先搜再发，九成问题有人问过。
- *FPiL（*Functional Programming in Lean*）*：本书第一卷的加长版，编程线的主攻教材，进阶章节全免费在线读。
- *TPiL4（*Theorem Proving in Lean 4*）*：证明线的系统参考书。不建议通读，当字典翻：卡在某个概念（归纳类型族、良构递归、元编程）时查对应章节。
- *Glimpse of Lean*：四个小时的交互式证明速览教程。第二卷读完想快速纵览全貌，或者想带同事入坑时用它。
- *Mathematics in Lean*：数学线的正课，配合 Mathlib 食用。走路线二的必读，其余路线可以跳过。
- *Mathlib API 文档*：查"这个定理在库里叫什么、在哪个模块"。写任何数学证明之前先翻它——你要的引理多半已经有人证过了。
- *Loogle（loogle.lean-lang.org）*：按类型模式搜 Mathlib 引理，比如搜 `(?a + ?b) * ?c = _` 找分配律。"我记得有这个定理但想不起名字"时的救星。
- *Moogle（moogle.ai）*：AI 语义搜索，用自然语言描述你想找的定理。和 Loogle 互补：一个按形状搜，一个按意思搜。
- *Natural Number Game*：游戏化入门，推荐朋友入坑的第一站——也是你自己巩固归纳法的最快方式。

# 20.3 结语
%%%
tag := "vol4-ch20-s6"
%%%



## 20.3.1 形式化思维给程序员的长期礼物
%%%
tag := "vol4-ch20-s7"
%%%



回到第 1 章那个比喻：Lean 是一个打三份工的人——白天做编程语言，晚上做证明助理，周末接形式化验证的私活。当时它是个悬念，现在它是三张你已经握在手里的路标：第一卷走过白天的路，第二卷走过晚上的路，第三卷在周末的私活里给排序算法开过证书，这一章则把三条路各自的下一站指给了你。

就算你以后再也不碰 Lean，这趟旅程也会留下几样拿不走的东西。一是*把话说精确的习惯*：写 `judge_of_eq` 之前，你得先想清楚"猜中"到底意味着什么——这种"先陈述、后实现"的肌肉，会让你在写普通代码时也不自觉地先把接口和不变量钉死。二是*对"确信"的分级感*：测试过的、评审过的、被证明过的，是三档不同强度的信心，你从此知道自己在哪一档、为什么。三是一种新的协作直觉：在 AI 批量生成代码的时代，"机器生成、机器检查、人来裁决"的分工正在成为常态，而你已经和检查员一方打过交道——证明器不怕你生成得快，它只怕你证不出来。

这本书的每一章都始于一个问题。下一章没有页码，问题由你来提——笔交给你了。

# 毕业项目
%%%
tag := "vol4-ch20-s8"
%%%



本章没有"动手试试"，只有三道毕业设计题。任选一道，或者全都要。

1. *验证一个你工作里的小工具函数。* 从真实项目里挑一个 30–80 行的纯函数（解析、校验、转换优先，别挑缠满依赖的），移植进一个 `lake new` 出来的库，陈述至少一条非平凡性质并证明。验收标准：`lake build` 干净通过；对性质定理运行 `#print axioms`，输出里没有 `sorryAx`；写一页 README，说明规范是怎么定的、证明卡在哪一步、你为此改没改原实现。
2. *把一个单文件程序工程化。* 拿猜数字游戏（或你写的任何单文件 Lean 程序）按 20.1 的方式拆成"厚库 + 薄 exe"。验收标准：纯逻辑、IO、入口分属不同模块，根模块只做 import；库里至少有一条关于纯逻辑的被证明性质；`lake build` 与 `lake exe` 通过；代码推上一个 git 仓库——从今天起，它靠 `lean-toolchain` 在任何机器上复现。
3. *数学向：通关 Natural Number Game，或向 Mathlib 提交一个 PR。* 验收标准：全部关卡通关记录，或一个被提交（不必被合并）的 PR 链接；外加三条你亲身体会到的 Mathlib 风格规则，写下来——这是你下一份贡献的入场券。

# 本章小结
%%%
tag := "vol4-ch20-s9"
%%%



- std 模板把项目分成 `[[lean_lib]]`（可复用、可证明的资产）和 `[[lean_exe]]`（入口薄的交付物，`root = "Main"`）；工程惯例是 exe 越薄越好，逻辑全部进库。
- 文件路径即模块名：`Guess/Basic.lean` 是模块 `Guess.Basic`；库根文件惯例只做 import，给用户一个 `import Guess` 的总入口；加文件不用改 `lakefile.toml`。
- Lean 的库可以同时住程序和关于程序的定理——这是"拆分"在 Lean 里多出来的理由：进库才有资格被证明。
- 三条进阶路线：软件验证（FPiL 进阶章 + 验证自己的小工具）、数学形式化（Natural Number Game → Mathematics in Lean → Mathlib 贡献）、工具开发（TPiL4 与 Metaprogramming in Lean 4 + 写自己的命令或策略）。
- 资源各有使用时机：文档站是总站，Zulip 问人，Loogle/Moogle 找引理，Playground 验证灵感。

# 下一站
%%%
tag := "vol4-ch20-s10"
%%%



没有下一站了——但书可以回头读：写毕业项目 1 卡住的，回第三卷补证明手艺；走数学线的，回第 18 章复习接入 Mathlib 的手续；三条路都想再权衡的，第 1 章的路线图值得你带着今天的眼光重读一遍。书合上了，Zulip 的 `new members` 频道还开着，我们在那里见。

```lean
end ChVol4Ch20
```
