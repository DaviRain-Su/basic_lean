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

#doc (Manual) "第18章 Mathlib 初探：站在巨人肩上" =>

%%%
tag := "ch-18"
file := "ch-18"
%%%

> *本章地图*
> - *前置章节*：第 13 章（自动化策略）。如果你跳过了它，只需要知道一件事：`ring`、`linarith`、`aesop` 这几个强力自动化策略不属于 Lean 核心库，是"外援"；本章就是把外援的娘家搬进你的项目。
> - *你将学到*：Mathlib 是什么、怎么把它接进自己的项目（附三个新手必踩的坑）、定理找不到名字时怎么搜、以及用它完整证明一个高中不等式。
> - *预计阅读时间*：约 40 分钟。

假设你想在 Lean 里证明一个高中学过的命题：对任意实数 a、b，有 4ab ≤ (a+b)²。你新建一个文件，信心满满地写下 `(a b : ℝ)`，编辑器立刻报错：`unknown identifier 'ℝ'`。

这不是你的错。先说一个反直觉的事实：*Lean 核心库里根本没有实数*。第 3 章我们见过的 `Float` 是浮点数、`Rat` 是有理数，而"真正的"实数——连同微积分、线性代数、群论、概率论、拓扑学——全都住在一个叫 Mathlib 的社区仓库里。这一章，我们把它请回家。

# 18.1 Mathlib 是什么
%%%
tag := "vol3-ch18-s1"
%%%



## 18.1.1 世界上最大的统一数学库之一
%%%
tag := "vol3-ch18-s2"
%%%



Mathlib（Lean 4 版常称 Mathlib4）是 Lean 社区共建的统一数学库：超过 150 万行形式化代码、数百名贡献者，覆盖代数、分析、拓扑、数论、组合、测度与概率、范畴论。在所有证明助手的数学库中，它是规模最大的单体式（monolithic）库。

"单体式"三个字值得展开。多数语言生态是散装仓库：A 的包定义了自己的"环"，B 的包定义了另一个，彼此不兼容。Mathlib 反其道而行：全库共享同一套类型类层级，任何定理只证一次、全库复用。本章后面你会看到一个具体例子——"平方非负"这条定理并不是针对实数证的，而是针对"任何满足一组条件的环"证的，实数只是白捡的实例。这种写法的代价是抽象，回报是复用；这正是第 6 章类型类机制在超大规模下的胜利。

这座大厦不是一天盖成的。Mathlib 起源于 Lean 3 时代：2017 年前后，Kevin Buzzard、Johan Commelin、Mario Carneiro 等数学家围绕 Lean 3 建起了这个库，把 Lean 从"一个不错的证明助理"改造成了"数学家的大规模协作平台"。Lean 4 发布后，社区又把整个库移植了过来——百万行级的形式化代码整体搬家，靠的是专门的移植工具加人海战术，这件事本身也是软件工程史上的奇观。你今天 `import` 的每一行，背后都是这套持续了近十年的协作。

协作方式上，它就是一家顶级开源项目：改动走 Pull Request 评审，全库持续集成，定理会被重构、改名、搬家。第 1 章讲的两个故事还记得吗——Liquid Tensor Experiment 里 Scholze 下的战书，PFR 项目里陶哲轩团队的蓝图式协作——全都发生在这个库的地基上。当时那是新闻；从这一章起，它是你的依赖。

对程序员来说，Mathlib 的价值分三层：

1. *海量已证引理*——列表、排列、算术、有限集上的常用事实几乎都有，不必重造轮子；
2. *自动化策略*——第 13 章点过名的 `ring`、`linarith`、`norm_num`、`aesop`，都由 Mathlib（或其依赖库）提供；
3. *类型类层级*——`CommRing`、`LinearOrder` 等抽象，让定理能以"最一般的形态"陈述和调用。

社区大本营在 Zulip（leanprover.zulipchat.com），API 文档在 leanprover-community.github.io/`mathlib4_docs`。先记住这两个地址，18.2 还会再请出两位帮手。

## 18.1.2 在项目中引入 Mathlib
%%%
tag := "vol3-ch18-s3"
%%%



先描述一个新手经典事故现场：你在项目里写下 `import Mathlib`，保存，VS Code 右下角开始转圈。你去吃了顿饭回来，它还在转；风扇狂转三个小时，编译的是整个 Mathlib 的源码。问题出在哪？出在你跳过了下面这套流程里的关键一步。

*推荐流程（官方模板，四行命令）：*

```
# 用 mathlib 当前的 toolchain 来执行 lake，新建一个带 math 模板的项目
%%%
tag := "vol3-ch18-s4"
%%%

lake +leanprover-community/mathlib4:lean-toolchain new my_math math
cd my_math
lake exe cache get   # 关键一步：下载社区预编译好的 Mathlib 产物
lake build           # 只编译你自己的代码，很快完成
```

逐条拆解。`lake +<toolchain>` 表示"临时用指定版本的 Lean 来运行 lake"，`math` 模板会替你在 `lakefile.toml` 里写好依赖、并把 `lean-toolchain` 对齐到 Mathlib 要求的版本。`lake exe cache get` 下载的是社区预编译好的 `.olean` 产物——打个比方，这像 `npm install` 直接拉预编译二进制，而不是把整棵依赖树从源码构建一遍。这个比喻在哪里失效？npm 的二进制按操作系统平台分，而 Mathlib 的缓存按 *toolchain 版本号*分：差一个小版本，整个缓存作废。这就是下面第一号坑。

*已有项目手动引入*：在 `lakefile.toml` 里加依赖块：

```
[[require]]
name = "mathlib"
scope = "leanprover-community"
```

然后对齐 toolchain、解析依赖、拉缓存：

```
# 直接用 mathlib 仓库的 lean-toolchain 覆盖你的，保证版本严丝合缝
%%%
tag := "vol3-ch18-s5"
%%%

curl -L https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
lake update          # 解析依赖，生成 lake-manifest.json（相当于 lock 文件）
lake exe cache get
```

如果你在旧教程里见过 `require "leanprover-community" / "mathlib"` 这种写法，那是旧式 `lakefile.lean` 配置文件的语法；本书统一用 TOML 配置，两者不要混写。

*新手三大坑，逐个认领：*

1. *lean-toolchain 没对齐。* 症状：`cache` 下载失败，或者下载完 `build` 时仍然从头编译。原因：Mathlib 的每个版本与唯一的 Lean toolchain 绑定，`lean-toolchain` 文件里差一个版本号，缓存就全部失效。解法：用 `math` 模板，或者像上面那样直接抓 Mathlib 的 `lean-toolchain` 来覆盖。
2. *忘记 `lake exe cache get`。* 症状：就是开头那个三小时转圈事故——Lean 从源码编译整个 Mathlib。解法：养成肌肉记忆，每次 `lake update` 或切换 toolchain 之后，都跑一次 `lake exe cache get`。
3. *`require` 写法不对。* 症状：`lake update` 报 `unknown package` 之类的错误。常见病因有三：在 TOML 里写了旧式 lean 语法；漏写或写错 `scope`；`name` 大小写不对（必须是全小写的 `"mathlib"`）。解法：照抄上面的 `[[require]]` 块。

怎么确认自己没踩坑？一个简单的验收标准：跑完 `lake exe cache get` 之后再 `lake build`，或者在 VS Code 里打开一个写着 `import Mathlib` 的文件，都应该在几十秒内就绪。如果你的风扇又开始哀嚎，回到上面三条逐一对照。

顺带一个体积预警：每个项目的 `.lake` 目录会吃掉好几 GB 磁盘，删项目时记得连它一起删。

*导入粒度。* 依赖接好之后，文件开头的 `import` 有讲究：

```
-- 以下 import 需在你的 Mathlib 项目（或 live.lean-lang.org）中运行
import Mathlib                  -- 整个库一把梭：最省事，加载最慢
import Mathlib.Tactic           -- 只导入全部自动化策略：本书推荐的入门配置
import Mathlib.Data.List.Basic  -- 细粒度导入：最快，但要知道定理住在哪个模块
```

入门阶段用 `import Mathlib.Tactic` 这个甜点配置就够了；等你在意编译速度，再去文档站查细粒度模块。另外，只想临时玩两把的话，在线环境 live.lean-lang.org 已经预装 Mathlib，浏览器里直接 `import` 即可，什么都不用装——但正经项目请走上面的流程，别偷懒。

# 18.2 用好巨人的肩膀
%%%
tag := "vol3-ch18-s6"
%%%



装好库只是入场仪式。真正的日常是：你卡在证明的半路，隐约觉得"这么显然的事实肯定有人证过"，却不知道它叫什么、住在哪。这一节我们解决两个问题：怎么找，以及找到之后怎么用它证一个完整的定理。

## 18.2.1 找定理的艺术
%%%
tag := "vol3-ch18-s7"
%%%



库装好了，新问题立刻出现：一百五十万行代码，你要的定理藏在哪个名字下面？猜猜看："加法交换律"叫 `Nat.add_comm` 还是 `Nat.add_commutative`？"长度分配到拼接上"又叫什么？猜名字这门手艺比你想象的耐用——Mathlib 的命名有规律：结论导向、下划线连接、模块名作前缀，比如 `List.length_append` 可以读作"length 作用在 append 上"。但更好的办法是让机器替你搜。

*第一招：`exact?` / `apply?` / `rw?`。* 这三个搜索策略是核心库自带的，不装 Mathlib 现在就能用。在证明里写下 `exact?`，Lean 会把当前目标拿去和已导入的所有定理的结论比对，找到了就说一句 "Try this"：

```
example (a b : Nat) : a + b = b + a := by
  exact?
-- Infoview 输出：Try this: exact Nat.add_comm a b
```

`apply?` 面向"形状像蕴含或传递"的定理，它会尝试把目标套到定理结论上、再反推前提。这个例子里，它连"其实一步 `exact` 就够了"都会直接告诉你：

```
example (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  apply?
-- Infoview 输出：Try this: exact Nat.le_trans h₁ h₂
```

`rw?` 专门搜"能改写当前目标的等式定理"：

```
example (xs ys : List Nat) :
    (xs ++ ys).length = xs.length + ys.length := by
  rw?
-- Infoview 输出：Try this: rw [List.length_append]
```

三点使用注意。第一，它们搜的是"当前已导入的库"——只导了核心库就搜核心库，`import Mathlib` 之后就搜全库，威力完全不是一个量级。第二，`rw?` 心情好时会一口气列出一长串候选（其中不乏离谱选项），挑最顺眼的那个即可。第三，也是工作流的关键：*"Try this" 是让你抄回去的*。搜到答案后，把建议替换成正式写法、删掉问号；问号留在定稿里既不雅观也更慢：

```
example (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b   -- 定稿：不带问号
```

*第二招：Loogle。* 网页工具，地址 loogle.lean-lang.org，按"类型形状"搜整个 Mathlib：输入模式，下划线当通配符。比如你在琢磨本章开头那个不等式，输入 `4 * _ * _ ≤ (_ + _) ^ 2`，它会命中一条叫 `four_mul_le_sq_add` 的定理——先记住这个名字，18.2.2 的收尾全靠它。Loogle 搜的是在线的 Mathlib 全库，不管你本地装没装。

*第三招：Moogle。* 地址 moogle.ai，走另一个极端：用自然语言搜。输入 "reverse of reverse of a list" 这样的描述，它用语义匹配找定理。经验法则：形状明确用 Loogle，只有模糊概念用 Moogle。

两条路都搜不到时的兜底方案：去文档站翻相关模块（比如列表的定理集中在 `Mathlib.Data.List` 一族模块下），或者上 Zulip 的 "new members" 频道提问——那个频道就是专门给新手的，别不好意思。

## 18.2.2 动手试试：用 Mathlib 证明一个高中不等式
%%%
tag := "vol3-ch18-s8"
%%%



回到本章开头：证明对任意实数 a、b，有 4ab ≤ (a+b)²。高中的做法是恒等变形：(a+b)² - 4ab = (a-b)² ≥ 0。我们把这个配方逐行翻译成 Lean。

*第一版：忠实翻译高中笔算。*（以下三段代码需在 Mathlib 项目中运行，也可以直接粘到 live.lean-lang.org。）

```
import Mathlib

theorem my_am_gm (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  -- 原料：平方非负。sq_nonneg 是用 Loogle 搜 "0 ≤ _ ^ 2" 找到的现成定理
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  calc
    4 * a * b = (a + b) ^ 2 - (a - b) ^ 2 := by
      ring        -- 纯恒等变形，ring 闭眼可证
    _ ≤ (a + b) ^ 2 := by
      linarith    -- 把 (a±b)² 当两个整体看：减去一个非负量只会变小
```

三步各用了一件本章的兵器：`sq_nonneg` 是搜出来的现成引理；`ring` 包办纯等式变形（它不懂大小关系，只认恒等式）；`linarith` 做线性推理收尾——注意它把 `(a+b)^2` 和 `(a-b)^2` 当作两个原子，并不展开：对原子而言，"X 减去一个非负的 Y，结果不超过 X"是线性事实，这就够了。

*第二版：自动化一步到胃。* `nlinarith` 是 `linarith` 的非线性加强版，会把喂给它的假设互相乘一乘，自己凑出平方展开：

```
theorem my_am_gm' (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
```

*第三版：残酷的一幕。* 前面用 Loogle 剧透过了——这条定理 Mathlib 里本来就有，名字就叫 `four_mul_le_sq_add`：

```
theorem my_am_gm'' (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 :=
  four_mul_le_sq_add a b
```

去文档站看一眼它的完整签名：它压根没提实数，而是对"线性有序的交换半环、再配几个小条件"陈述的——实数、有理数、自然数全是白捡的实例。这就是 18.1.1 说的"以最一般的形态陈述"。

那前两版白证了吗？没有。`sq_nonneg` 找原料、`ring` 做变形、`(n)linarith` 收尾，这三招在下一个、下下个定理里还会反复出场。用 Mathlib 的日常就是这样：一半证明是搜出来的，另一半是这三板斧拼出来的。

# 动手试试
%%%
tag := "vol3-ch18-s9"
%%%



1. *（模仿）把项目搭起来。* 照 18.1.2 的推荐流程建一个 `my_math` 项目：模板、cache、build 三步走。完成后打开 `lakefile.toml` 和 `lean-toolchain`，确认依赖写法与版本号各是什么。机器慢或不方便联网的话，这一步可以只在 live.lean-lang.org 里体验。
2. *（模仿）搜索策略上手。* 在*不引入 Mathlib* 的普通文件里，用 `exact?` 证明 `example (a b : Nat) : a * b = b * a := by exact?`，然后把 "Try this" 的建议替换进代码，确认编译通过。
3. *（破坏式）制造并诊断两个事故。* (a) 把 `lakefile.toml` 里的 `name = "mathlib"` 改成 `name = "Mathlib"`，跑 `lake update`，把报错抄下来并用自己的话解释；(b) 改回去，再把 `lean-toolchain` 改成随便一个旧版本号，跑 `lake exe cache get`，观察它的反应。这两个事故分别对应 18.1.2 里的第几号坑？
4. *（模仿，需 Mathlib 环境）* 模仿 18.2.2，证明平方平均的另一个配方：对任意实数 a、b，有 2ab ≤ a² + b²。提示：原料还是 `sq_nonneg (a - b)`，收尾可以 `ring` 加 `linarith`，也可以 `nlinarith` 一步到位。
5. *（创造）搜索引擎实战。* 打开 loogle.lean-lang.org，用你自己设计的搜索式找到"列表反转两次等于自身"这条定理（第 15 章我们亲手证过的那个），记下它的全名；再去 moogle.ai 用自然语言描述搜同一个事实，比较两家的结果。

## 参考解答
%%%
tag := "vol3-ch18-s10"
%%%



1. `lakefile.toml` 里应有 `[[require]]` 块（`name = "mathlib"`、`scope = "leanprover-community"`）；`lean-toolchain` 是单行文件，内容与 Mathlib 当前要求的版本一致，形如 `leanprover/lean4:v4.x.x`。
2. 搜索给出的建议是 `exact Nat.mul_comm a b`（实测核心库即可搜到）。替换后的定稿：`example (a b : Nat) : a * b = b * a := by exact Nat.mul_comm a b`。
3. (a) 报 `unknown package` 一类错误——依赖名大小写敏感，`Mathlib` 与 `mathlib` 是两个名字，对应第 3 号坑；(b) 缓存服务于"toolchain × Mathlib 版本"的精确组合，改了 toolchain 后 `cache get` 要么找不到对应缓存、要么拉来的缓存无法使用，对应第 1 号坑。把两处改回原样即可恢复。
4. 一步到位版（需在 Mathlib 项目中运行）：

```
theorem two_mul_le_sq_add (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
```

   手工翻译版：`have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)`，然后 `calc` 中先 `2 * a * b = a ^ 2 + b ^ 2 - (a - b) ^ 2 := by ring`，再 `_ ≤ a ^ 2 + b ^ 2 := by linarith`。
5. `List.reverse_reverse`。Loogle 里可以搜 `List.reverse (List.reverse _) = _` 这样的模式；Moogle 里直接描述"reverse a list twice"即可。

# 本章小结
%%%
tag := "vol3-ch18-s11"
%%%



- Lean 核心库里没有实数；严肃数学几乎全在 Mathlib——所有证明助手中规模最大的单体数学库，全库共享一套类型类层级，任何定理只证一次。
- 接入四步：`math` 模板（或手写 `[[require]]`）→ toolchain 对齐 → `lake exe cache get` → `lake build`。三大坑：toolchain 不匹配、忘拉 cache、`require` 写错；其中忘拉 cache 的代价是数小时编译。
- 导入甜点配置是 `import Mathlib.Tactic`；临时体验可以用预装 Mathlib 的 live.lean-lang.org。
- 找定理三件套：`exact?`/`apply?`/`rw?` 搜当前已导入的库，Loogle 按类型形状搜全库，Moogle 按自然语言搜；"Try this" 要抄回源码定稿。
- 证不等式三板斧：`sq_nonneg` 供原料、`ring` 做恒等变形、`(n)linarith` 收尾；证完记得再搜一遍——很可能库里已有更一般的版本。

# 下一站
%%%
tag := "vol3-ch18-s12"
%%%



第三卷到此收官。第 19 章进入第四卷，我们拆开看一件本章一直在白嫖的东西：类型类推断——为什么 `sq_nonneg` 用在 `ℝ` 上时，Lean 自己就知道 `ℝ` 满足那一长串条件？想先继续数学方向的读者，可以直接去读社区教材 *Mathematics in Lean*。
