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

#doc (Manual) "第10章 Tactic 证明：与 Lean 下指导棋" =>

%%%
tag := "ch-10"
file := "ch-10"
%%%

```lean
namespace ChVol2Ch10
```

> *本章地图*
> - *前置章节*：第 9 章（命题即类型与证明项）。如果你跳过了它，只需要知道：命题是类型、证明是项，`p → q` 的证明就是一个把 `p` 的证据变成 `q` 的证据的函数，`⟨hp, hq⟩` 是 `p ∧ q` 的证据。
> - *你将学到*：`by` 代码块怎么进入 tactic 模式；Infoview 里"目标状态"的读法；`intro`/`exact`/`apply` 三剑客；`constructor`/`cases`/`rcases` 的拆与建；`rfl`/`assumption`/`contradiction` 三个收尾动作；`sorry` 增量工作流及其代价。
> - *预计阅读时间*：约 45 分钟（含练习）。

第 9 章里我们写证明的方式是"一口气写完"：把整个证明项当作一个表达式构造出来，交给 Lean 检查。这像下盲棋——你得在脑子里推演完整盘棋，落子之前不许看棋盘。命题一复杂，比如 `p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r)`，证明项写到第三层括号时，你大概率已经忘了自己手上还有什么牌。

能不能下一步、看一步？每落一子，Lean 立刻告诉你：现在轮到你证什么、你手里有哪些假设可用。这就是 tactic（策略）模式——Lean 陪你下指导棋，而 Infoview 就是那块随时更新的棋盘。

# 10.1 进入 tactic 模式
%%%
tag := "vol2-ch10-s1"
%%%



## 10.1.1 `by` 代码块：目标与假设的读法
%%%
tag := "vol2-ch10-s2"
%%%



在任何期待一个项的地方，写上 `by` 再加一段缩进的指令序列，就进入了 tactic 模式。先来个最小对比，同一个定理的两种写法：

```lean
-- 第 9 章的写法：直接给出证明项
theorem swapAnd₁ (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  ⟨hp, hq⟩

-- tactic 写法：by 后面跟一串"动作"
theorem swapAnd₂ (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  -- 此刻 Infoview 显示：
  --   p q : Prop
  --   hp : p
  --   hq : q
  --   ⊢ p ∧ q
  exact ⟨hp, hq⟩
```

把光标放在 `by` 块内部（没有 IDE 的话，先读注释里的快照），Infoview 显示的东西叫*目标状态*（goal state），它是本章最重要的阅读材料。竖线 `⊢`（turnstile，输入 `\|-`）是棋盘的分界线：

- `⊢` *右边*是当前要证的目标（goal）：这里是 `p ∧ q`。
- `⊢` *左边*每一行 `名字 : 类型` 是局部上下文，也就是你手上的牌：变量 `p q : Prop`，假设（hypothesis）`hp : p`、`hq : q`。

每条 tactic 就是一个动作：它把当前目标变换成零个或多个新目标。所有目标都被关掉，证明就完成了。上面这盘棋一手就将军了——`exact ⟨hp, hq⟩` 说"我手上的项恰好就是目标要的项"，游戏结束。

下棋的比喻先放在这，但有一处它会失效，而且越早知道越好：*tactic 不是程序的运行时指令，而是"如何搭出证明项"的施工命令*。整盘棋下完后，Lean 会把你的动作序列编译回一个普普通通的证明项。不信我们让 Lean 把两份证明都打印出来：

```lean
theorem test₁ (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  ⟨hp, hq, hp⟩

theorem test₂ (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp

#print test₁
-- theorem test₁ : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
-- fun p q hp hq => ⟨hp, ⟨hq, hp⟩⟩

#print test₂
-- theorem test₂ : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
-- fun p q hp hq => ⟨hp, ⟨hq, hp⟩⟩
```

逐字节相同。风格是写给人看的，证明项才是交给内核的。这也意味着两种风格可以随意混用，后面我们会看到例子。

`tactic` 模式真正的杀手锏是*增量工作流*：棋走到一半，你可以故意留一个空位，让 Lean 告诉你还剩什么。这个空位叫 `sorry`：

```
theorem swapAndDraft (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq =>
    constructor
    · sorry          -- 左边这手还没想好，先欠着
    · exact hp

#print axioms swapAndDraft
-- 'swapAndDraft' depends on axioms: [sorryAx]
```

VS Code 里把光标放在 `sorry` 上，Infoview 会显示这个位置剩余的目标（这里是 `⊢ q`，手上有 `hp : p` 和 `hq : q`）。文件也能编译，但 Lean 会给出警告 `declaration uses 'sorry'`。不在 IDE 里时还有一个更原始的办法：把那一手直接空着不写，编译器会报错 `unsolved goals` 并把剩余目标原样打印出来——报错信息就是棋盘。

`sorry` 欠下的债是有账可查的。每个 `sorry` 在编译产物里都变成一次对公理 `sorryAx` 的调用——一个"我说的都是真的，别问"公理。上面代码块末尾的 `#print axioms` 就是查账：看到 `sorryAx` 出现在依赖里，就等于看到证明里还埋着未填的坑。养成习惯：重要定理证完后 `#print axioms` 一次。干净的输出是 `'test₂' does not depend on any axioms`；出现那三个标准公理（`propext`、`Classical.choice`、`Quot.sound`）是数学库的日常，但 `sorryAx` 永远不该出现在成品里。

## 10.1.2 `intro` / `exact` / `apply` 三剑客
%%%
tag := "vol2-ch10-s3"
%%%



整个 tactic 工具箱有几十件工具，但绝大多数证明里出场率最高的是三件：`intro`、`exact`、`apply`。它们分别对应第 9 章的三个项级操作：λ 抽象、给出完整的项、函数应用。我们一个一个看，每一步都盯住棋盘。

目标是 `p → q → p`。箭头意味着什么？意味着"把前提拿进手里"。`intro` 就是伸手的动作：

```lean
example (p q : Prop) : p → q → p := by
  -- ⊢ p → q → p
  intro hp
  -- 棋盘变成：
  --   hp : p
  --   ⊢ q → p
  intro hq
  -- 棋盘变成：
  --   hp : p
  --   hq : q
  --   ⊢ p
  exact hp
```

`intro hp` 把目标 `p → (q → p)` 的前提 `p` 挪进上下文并命名为 `hp`，目标随之缩短为 `q → p`。这和项风格里写 `fun hp => ...` 是同一个动作，只不过视角反了过来：项风格是你主动包一层 λ，tactic 模式是 Lean 把目标一层层剥给你看。最后一手 `exact hp` 将军。也可以一次拿两张牌：`intro hp hq`，效果相同。

`exact` 是终局动作，但它不挑食——任何项都收，包括嵌套的 `by` 块。所以两种风格真的能混着写：

```lean
example (p q : Prop) (h : p ∧ q) : q ∧ p :=
  ⟨by exact h.right, h.left⟩   -- 项里嵌 by，by 里又给出项
```

第三件 `apply` 需要换个脑子。下棋时不总是从手上的牌往前推，高手也从将死局面倒推。"我要证 `r`，谁直接给我 `r`？假设 `h₂ : q → r`——那就先把 `q` 证出来。"这就是 `apply`：

```lean
example (p q r : Prop) (h₁ : p → q) (h₂ : q → r) : p → r := by
  intro hp
  --   hp : p
  --   ⊢ r
  apply h₂
  -- h₂ 的结论是 r，与目标吻合；前提 q 变成新目标：
  --   ⊢ q
  apply h₁
  -- 同理，目标退到：
  --   ⊢ p
  exact hp
```

注意目标的变化方向：`apply h₂` 之后目标从 `r` *倒退*成 `q`。`apply` 是逆向推理——拿一个结论与目标合一，然后把它的前提变成新目标。读 `apply` 链时从后往前读，就是一条正向的推理链。

`apply` 遇上多参数的构造子，会一口气生出多个子目标。回头看 10.1.1 的 `test₂`：`apply And.intro` 时棋盘变成两个目标：

```
-- apply And.intro 之后，Infoview 显示两个棋盘：
--   case left
--   hp : p
--   hq : q
--   ⊢ p
--
--   case right
--   hp : p
--   hq : q
--   ⊢ q ∧ p
```

每个子目标带一个 `case` 标签（`case left`、`case right`），Lean 按顺序把它们摆在你面前，你挨个关掉。怎么有秩序地逐个处理，马上就是下一节的话题。

# 10.2 常用策略动作
%%%
tag := "vol2-ch10-s4"
%%%



## 10.2.1 `constructor` / `cases` / `rcases`：拆与建
%%%
tag := "vol2-ch10-s5"
%%%



归纳类型有两副面孔：构造它用构造子，分解它用模式匹配。tactic 世界里对应两个动作：`constructor` 是"建"——对当前目标应用其类型的构造子；`cases` 是"拆"——把一个假设按构造子分情形。一个对付 `⊢` 右边，一个对付左边。用 `p ∧ q → q ∧ p` 这盘棋看清楚：

```lean
theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  --   h : p ∧ q
  --   ⊢ q ∧ p
  cases h with
  | intro hp hq =>
    -- 拆开 h，两张牌到手：
    --   hp : p
    --   hq : q
    --   ⊢ q ∧ p
    constructor
    -- 目标是 And，constructor 应用 And.intro，
    -- 生出两个子目标 case left ⊢ q 和 case right ⊢ p
    case left => exact hq
    case right => exact hp
```

三个新东西一次出现了，分开说。

`cases h with | intro hp hq => ...`：`And` 只有一个构造子 `And.intro`，所以只有一种情形；`intro hp hq` 给拆出来的两个字段起名。如果假设是 `Or`，就有两种情形，棋盘裂成两半：

```lean
theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => exact Or.inr hp   -- 情形一：hp : p，证 q ∨ p，走右边
  | inr hq => exact Or.inl hq   -- 情形二：hq : q，证 q ∨ p，走左边
```

`constructor` 是"应用当前目标类型的（首个可用）构造子"。目标是 `q ∧ p` 时它等价于 `apply And.intro`；目标是 `q ∨ p` 时它会试 `Or.inl`——但别依赖这种猜测，析取还是显式 `apply Or.inr` 更诚实。`constructor` 真正的价值在于你不必记住构造子的名字。

`case left => ...` 是*聚焦语法*：指明"接下来这段只处理这个子目标"。另一种更轻的写法是项目符号 `·`（输入 `\.`），把处理某个子目标的代码缩进成一块。两种写法都推荐，原因很实际：不用聚焦时 tactic 按顺序作用于"当前第一个目标"，证明一复杂，你自己都会搞混在走哪盘棋。

拆的东西一嵌套，`cases` 套 `cases` 就显得笨。`rcases` 允许你直接用模式一把拆到底，写法和匿名构造子记号 `⟨_, _⟩` 互为镜像：

```lean
example (p q r : Prop) : p ∧ (q ∧ r) → r ∧ p := by
  intro h
  rcases h with ⟨hp, hq, hr⟩
  -- 一步拆平嵌套的合取：
  --   hp : p
  --   hq : q
  --   hr : r
  --   ⊢ r ∧ p
  exact ⟨hr, hp⟩
```

`rcases` 是模式驱动的：圆括号/尖括号写多深，它就拆多深。拆 `Or` 时模式写成 `⟨hp⟩ | ⟨hq⟩`（竖线分情形）。新版本 Lean 的核心库已内置 `rcases`；老项目里它来自 Mathlib，如果哪天你的环境报 `unknown tactic`，记得检查 import。

这里插一个新手必踩的坑。`cases h` 不写 `with` 也合法，Lean 会自动起名——但这些名字是*不可访问的*（inaccessible），在 Infoview 里带着一把小剑 `✝`：

```lean
example (p q : Prop) (h : p ∧ q) : q ∧ p := by
  cases h
  -- Infoview 显示：
  --   case intro
  --   left✝ : p
  --   right✝ : q
  --   ⊢ q ∧ p
  rename_i hp hq     -- 按出现顺序重命名最近引入的不可访问假设
  -- 现在干净了：
  --   hp : p
  --   hq : q
  --   ⊢ q ∧ p
  exact ⟨hq, hp⟩
```

`left✝` 这样的名字你没法在代码里引用（硬敲进去会报未知标识符），`rename_i` 按引入顺序把它们换成正经名字。坑在于顺序：`rename_i hp hq` 里第一个名字给第一个引入的假设，想反了类型就对不上。所以能写 `with` 就写 `with`，`rename_i` 是补救措施，不是首选。

## 10.2.2 `rfl`、`assumption`、`contradiction`：收尾小动作
%%%
tag := "vol2-ch10-s6"
%%%



棋到残局，三枚常用的小棋子。

`rfl` 关闭一切*定义相等*的等式目标——两边能算出同一个值就算赢，不需要任何假设：

```lean
example : 2 + 3 = 5 := by rfl
example (x : Nat) : x + 0 = x + 0 := by rfl
```

第一行能过，是因为 Lean 内核真的会把 `2 + 3` 算成 `5`。第二行两边长得一模一样，更不在话下。但"能算出来"这条边界比你想的微妙，试一对看起来像孪生的命题：

```
example (x : Nat) : x + 0 = x := rfl   -- 通过
example (x : Nat) : 0 + x = x := rfl   -- 报错：Type mismatch
```

为什么厚此薄彼？核心库里 `Nat` 的加法是*对第二个参数*递归定义的：`x + 0` 按定义直接展开成 `x`，所以两边定义相等；而 `0 + x` 卡在变量 `x` 上算不动，必须对 `x` 做归纳才能证——那是下一卷归纳法章节的活儿。`rfl` 检验的是"按定义算到底是否相等"，不是"数学上是否相等"，这条缝以后会反复硌脚，先记住它的存在。

`assumption` 在上下文里翻牌：找到类型与目标完全吻合的假设就关上，找不到就报错。它常跟在 `apply` 链的末尾扫尾：

```lean
example (x y z w : Nat) (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans h₁    -- ⊢ y = w
  apply Eq.trans h₂    -- ⊢ z = w
  assumption           -- 上下文里的 h₃ : z = w 正好吻合
```

最后一步写 `exact h₃` 当然也行。`assumption` 的好处是抗重构：假设改了名字，证明不用跟着改。

`contradiction` 是掀桌子的权利：只要上下文里有一对互相矛盾的假设（`hp : p` 与 `hnp : ¬p`），任何目标都能直接判负——对方无棋可走，这盘你赢，管目标是什么：

```lean
example (p : Prop) (hp : p) (hnp : ¬p) : 0 = 1 := by
  --   hp : p
  --   hnp : ¬p
  --   ⊢ 0 = 1     ← 目标离谱也没关系
  contradiction
```

直觉来自爆炸原理：矛盾推出一切。`¬p` 按定义就是 `p → False`，`hnp hp` 造出 `False`，而 `False` 能消去到任意命题——`contradiction` 把这一串动作打包成一手。它找不到矛盾时会干脆地报错 `Tactic 'contradiction' failed` 并附当前棋盘，不会蒙混过关。

# 10.3 从证明项到 tactic 的翻译练习
%%%
tag := "vol2-ch10-s7"
%%%



学到这里，你手里有两套语言描述同一种东西。掌握它们的最好办法是做翻译：把第 9 章的证明项逐条改写成 tactic 版本，体会"同一份证明的两种写法"。先示范一条：

```lean
-- 第 9 章的证明项版本（andSwap，假设写在冒号左边）
theorem and_swap_term (p q : Prop) (h : p ∧ q) : q ∧ p :=
  ⟨h.right, h.left⟩

-- 逐句对译成 tactic（这次把假设挪回箭头右边，从 intro 开始）
theorem and_swap_tac (p q : Prop) : p ∧ q → q ∧ p := by
  intro h            -- 把前提拿进手里，对应第 9 章写在左边的 (h : p ∧ q)
  constructor        -- ⟨_, _⟩       ：目标是合取，拆成两半
  · exact h.right    -- 第一格填 h.right
  · exact h.left     -- 第二格填 h.left
```

对译规则几乎机械，一张表就能装下：

:::table +header
*
  * 证明项（第 9 章）
  * tactic（本章）
  * 动作方向
*
  * `fun h => ...`
  * `intro h`
  * 前提入袋，目标缩短
*
  * 完整的项 `t`
  * `exact t`
  * 一手将军
*
  * 函数应用 `f a b`
  * `apply f` 再补参数
  * 结论对准目标，前提变新目标
*
  * `⟨a, b⟩`（造证据）
  * `constructor` 或 `exact ⟨a, b⟩`
  * 建
*
  * `match h with ...`
  * `cases h with ...` / `rcases`
  * 拆
:::

剩下的三条留给你在练习里翻——翻完对照参考解答时，重点体会哪一版更能让你"边写边看"。

两种风格怎么选？经验法则很简单：*一眼能看穿的证明写项，需要试探的证明用 tactic*。`⟨h.right, h.left⟩` 这种一行流的交换律，写成 `by intro h; constructor; ...` 纯属给自己加戏；但只要证明长到需要分支、需要倒推、或者你压根不确定下一步走什么，tactic 模式的棋盘就是刚需。真实项目里常见的是混合策略：先用 tactic 把骨架趟出来（`sorry` 开路，逐步填坑），读得顺的关键引理再收成项风格。官方教程 *Theorem Proving in Lean 4* 把这称为"两种风格自由混合"，并没有正统之争——编译出来的证明项反正是同一种东西。

# 动手试试
%%%
tag := "vol2-ch10-s8"
%%%



1. *（模仿）* 用 tactic 模式证明 `p → q → p`，每一步用注释记下目标状态。提示：两个 `intro` 一个 `exact`。

2. *（翻译）* 把第 9 章的假言三段论证明项（`trans3`，当时 `p q r` 由 `variable` 引入，这里把参数显式写出）译成 tactic 版本：

```lean
theorem trans3 (p q r : Prop) (h₁ : q → r) (h₂ : p → q) : p → r :=
  fun h₃ =>
  show r from h₁ (h₂ h₃)
```

3. *（翻译）* 不用 `cases`，只用 `intro`/`constructor`/`exact` 和投影 `h.left`、`h.right`，证明 `p ∧ q → q ∧ p`。（提示：`constructor` 拆出两个子目标后，用 `·` 聚焦分别填。）

4. *（破坏式练习）* 把第 3 题里两个 `exact` 的内容对调——第一个子目标填 `h.left`，第二个填 `h.right`。编译，读报错。你应该看到两条 `Type mismatch`：第一条告诉你 `h.left` 的类型是 `p` 但目标要 `q`。再删掉其中一行 `exact`，观察 `unsolved goals` 报错如何把剩余棋盘打印给你。这两条错误信息是以后每天打交道的老朋友，值得现在认识。

5. *（工作流）* 用 `sorry` 把 `or_swap`（`p ∨ q → q ∨ p`）的一个分支欠着，跑 `#print axioms` 确认 `sorryAx` 出现；然后补上这一手，再跑一遍，确认输出变成 `does not depend on any axioms`。

# 参考解答
%%%
tag := "vol2-ch10-s9"
%%%



```lean
-- 第 1 题
theorem t1 (p q : Prop) : p → q → p := by
  intro hp     -- hp : p ⊢ q → p
  intro hq     -- hp : p, hq : q ⊢ p
  exact hp

-- 第 2 题
theorem trans3_tac (p q r : Prop) (h₁ : q → r) (h₂ : p → q) : p → r := by
  intro h₃
  apply h₁     -- ⊢ q
  apply h₂     -- ⊢ p
  exact h₃

-- 第 3 题
theorem and_swap_proj (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  constructor
  · exact h.right
  · exact h.left
```

第 4 题里对调后的报错长这样（行号以你的文件为准）：

```
-- error: Type mismatch
--   h.left
-- has type
--   p
-- but is expected to have type
--   q
```

第 5 题的工作流要点：`sorry` 不是"跳过检查"，而是"暂时赊账"。`#print axioms` 是催账单——只要账单上还有 `sorryAx`，这个定理就不能算证完。

# 本章小结
%%%
tag := "vol2-ch10-s10"
%%%



- `by` 进入 tactic 模式；Infoview 里 `⊢` 左边是假设、右边是目标，每条 tactic 把目标变换成零个或多个新目标。
- tactic 是施工命令，不是运行时指令；`#print` 可见 tactic 版与项版产出完全相同的证明项，两风格可任意混用。
- `intro`/`exact`/`apply` 对应 λ 抽象、给出项、逆向应用；`constructor` 建目标、`cases`/`rcases` 拆假设；`rfl`/`assumption`/`contradiction` 负责收尾。
- `sorry` 和空目标是增量开发的双拐；用 `#print axioms` 查账，成品里不许出现 `sorryAx`。
- 自动生成的假设名带 `✝`，不可引用；能写 `with` 就写，`rename_i` 留作补救。多目标用 `case` 或 `·` 聚焦。

# 下一站
%%%
tag := "vol2-ch10-s11"
%%%



本章的动作大多围着 `∧`、`∨`、`→` 打转，我们只是"会用"，还没把它们当主角端详。下一章把每个联结词和量词请上台逐个拆解：`¬` 为什么是一顶写着 `False` 的帽子、`∃` 的证据为什么是一对"见证加证书"，以及什么时候需要请出经典逻辑的排中律。想直奔自动化武器的读者，可以先翻到 `simp`/`omega` 那一章，但建议至少把联结词的引入/消去规则带走。

```lean
end ChVol2Ch10
```
