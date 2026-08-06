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

#doc (Manual) "第11章 逻辑积木：联结词与量词" =>

%%%
tag := "ch-11"
file := "ch-11"
%%%

```lean
namespace ChVol2Ch11
```

> *本章地图*
> - *前置章节*：第 9、10 章（命题即类型、策略基本动作）。如果你跳过了它们，只需要知道：命题 `p : Prop` 本身是个类型，`hp : p` 读作"hp 是 p 的证据"；`by` 进入策略模式，`intro` 把前提搬进上下文，`exact` 用一项证据精确关门，Infoview 里 `⊢` 右边是当前目标、左边是能用的假设。
> - *你将学到*：每个逻辑联结词的两个方向——怎么造证据（引入规则）、怎么拆证据（消去规则）；`∧ ∨ ¬ → ↔` 与 `True False` 的全套用法；`∀` 其实就是依赖函数类型；`∃` 的"打包证据/拆包证据"固定套路；什么时候可以合法地"耍赖"使用排中律。
> - *预计阅读时间*：约 45 分钟（含练习）。

上一章我们靠 `intro`、`exact`、`apply` 三剑客证出了 `p → q → p` 这类纯蕴涵命题。趁热打铁，来证一个看起来同样无害的：

```
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  exact hp   -- 类型的不匹配：hp 的类型是 p，但目标要求 p ∧ q
```

编译器当场拒绝，报错是 "Type mismatch: `hp` has type `p` but is expected to have type `p ∧ q`"——`hp` 是 `p` 的证据，而目标要的是 `p ∧ q` 的证据。`exact` 不接受"差不多"，只接受"类型严丝合缝"。那 `p ∧ q` 的证据长什么样？谁来造、怎么造？

答案比想象中整齐：*每个联结词只管两件事——怎么造（引入规则）和怎么拆（消去规则）*。学会这十几条规则，你就拿到了全部命题逻辑的积木。这一章我们把每块积木翻过来，看清它的凸点和凹点。

# 11.1 命题联结词
%%%
tag := "vol2-ch11-s1"
%%%



## 11.1.1 ∧ 与 ∨：构造与分解
%%%
tag := "vol2-ch11-s2"
%%%



先看 `∧`（输入 `\and`）。造一个 `p ∧ q` 的证据，需要同时交出 `p` 的证据和 `q` 的证据——这个打包动作叫 `And.intro`：

```lean
variable {p q r : Prop}

-- 项风格：And.intro 把两份证据打包成一份
example (hp : p) (hq : q) : p ∧ q := And.intro hp hq

-- 更常用的写法：匿名构造子 ⟨⟩（输入 \<\>），Lean 按目标类型自动配上 And.intro
example (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
```

策略风格里，对应动作是 `constructor`——对单构造子类型，它就是"应用那个唯一的构造子"：

```lean
example (hp : p) (hq : q) : p ∧ q := by
  -- 初始目标：hp : p, hq : q ⊢ p ∧ q
  constructor
  -- 拆成两个子目标：⊢ p 和 ⊢ q
  · exact hp
  · exact hq
```

这是本章第一个"前后对照"，值得看仔细：`constructor` 之前只有一个目标 `p ∧ q`，之后变成两个子目标 `p` 和 `q`，用 `·`（输入 `\.`）逐个聚焦关掉。*造合取 = 交两份作业。*

拆合取反过来：从 `h : p ∧ q` 里把两份证据分别取出来。项风格用 `.left` 和 `.right`：

```lean
example (h : p ∧ q) : q ∧ p := ⟨h.right, h.left⟩
```

策略风格里更顺手的是 `cases`，它把 `h` 当场拆成零件，直接进上下文：

```lean
example (h : p ∧ q) : q ∧ p := by
  -- 初始目标：h : p ∧ q ⊢ q ∧ p
  cases h with
  | intro hp hq =>
    -- 拆包后：hp : p, hq : q ⊢ q ∧ p
    exact ⟨hq, hp⟩
```

`| intro hp hq` 这个名字来自 `And` 的唯一构造子 `And.intro`——`cases` 要求你按构造子分情形，而 `∧` 只有一种造法，所以只有一个分支，拆出来的两个零件顺手命名为 `hp`、`hq`。

再看 `∨`（输入 `\or`）。造 `p ∨ q` 的证据和造 `p ∧ q` 有一个本质区别：*你必须亮明选哪一边*，并且交出那一边的真凭实据：

```lean
example (hp : p) : p ∨ q := Or.inl hp   -- 选左边，交出 p 的证据
example (hq : q) : p ∨ q := Or.inr hq   -- 选右边，交出 q 的证据
```

`inl` 是 injection left，`inr` 是 injection right。注意这里没有一点含糊的余地：你不能说"p 和 q 里总有一个对吧"然后两手一摊——证据必须落在具体一边上。记住这个"亮明立场"的要求，它是 11.3 节排中律故事的伏笔。

拆析取是*分情形证明*：`h : p ∨ q` 告诉你两边必有一边成立，但你不知道是哪边，所以两种情形都得把结论证出来：

```lean
example (h : p ∨ q) : q ∨ p := by
  -- 初始目标：h : p ∨ q ⊢ q ∨ p
  cases h with
  | inl hp =>
    -- 情形一：hp : p ⊢ q ∨ p，选右边
    exact Or.inr hp
  | inr hq =>
    -- 情形二：hq : q ⊢ q ∨ p，选左边
    exact Or.inl hq
```

`∨` 有两个构造子，所以 `cases` 给出两个子目标——*拆析取 = 每种可能性各交一份作业*。项风格的等价物是 `Or.elim`，它把"两个分支各一个函数"收进一次调用：

```lean
example (h : p ∨ q) : q ∨ p :=
  Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)
```

到此，两块积木的四个方向都齐了。把本章的积木画成一张速查表，后面每一小节都是在给这张表添行：

:::table +header
*
  * 联结词
  * 怎么造（引入）
  * 怎么拆（消去）
*
  * `p ∧ q`
  * `And.intro hp hq` 或 `⟨hp, hq⟩`；策略：`constructor`
  * `h.left`、`h.right`；策略：`cases h with \
  * intro hp hq => …`
*
  * `p ∨ q`
  * `Or.inl hp` 或 `Or.inr hq`
  * 分情形：策略 `cases h with \
  * inl … \
  * inr …`；项风格 `Or.elim`
*
  * `p → q`
  * `fun hp => …`；策略：`intro hp`
  * 函数应用：`h hp`
*
  * `¬p`（即 `p → False`）
  * 同上——它就是个箭头
  * 同上：`hnp hp : False`
*
  * `False`
  * （造不出来）
  * `False.elim h` 或 `absurd`，可推出任何命题
*
  * `True`
  * `True.intro` 或 `trivial`
  * （没什么可拆的）
*
  * `p ↔ q`
  * `Iff.intro h₁ h₂` 或 `⟨h₁, h₂⟩`；策略：`constructor`
  * `h.mp : p → q`、`h.mpr : q → p`
*
  * `∀ x, P x`
  * `fun x => …`；策略：`intro x`
  * 函数应用：`h a`
*
  * `∃ x, P x`
  * `⟨见证, 证据⟩`；策略：`exact ⟨a, ha⟩`
  * 拆包：`obtain ⟨x, hx⟩ := h`
:::

这张表有一个漂亮的对称性：*引入规则回答"目标长成这样时我该怎么办"，消去规则回答"手里有这样一个假设时我能怎么办"。* 证题的全部动作，就是在两列之间来回切换。

## 11.1.2 ¬ 与 → 与 ↔：False、absurd、Iff.intro
%%%
tag := "vol2-ch11-s3"
%%%



`¬p`（输入 `\n` 或 `\not`）是新符号，但它背后*没有任何新东西*。在 Lean 里 `¬p` 是一个缩写，展开就是 `p → False`——"p 能推出矛盾"。不信可以让 Lean 自己说：

```lean
-- Iff.rfl 能成立，说明左右两边根本就是同一个类型，不只是互相蕴涵
example : ¬p ↔ (p → False) := Iff.rfl
```

这个定义立刻解释了一件新手常觉得神奇的事：为什么对 `¬p` 目标也能用 `intro`？因为目标 `¬p` 展开就是 `p → False`，`intro` 把 `p` 的证据搬进来，剩下的任务是造出 `False`——通常靠把已有的矛盾假设组合出来。比如逆否命题的一半：

```lean
example (hpq : p → q) (hnq : ¬q) : ¬p := by
  intro hp
  -- hp : p ⊢ False
  -- hpq hp : q，而 hnq : ¬q 即 q → False，接上去就是 False
  exact hnq (hpq hp)
```

读这个证明项 `hnq (hpq hp)` 的方式和读普通函数复合一模一样：证据 `hp` 先经过 `hpq` 变成 `q` 的证据，再经过 `hnq` 变成 `False` 的证据。第 9 章说的"蕴涵就是函数类型"在这里全盘兑现——*否定没有自己的规则，它蹭的是箭头的规则。*

`False` 是这张表里最特别的一块积木：它*没有引入规则*。这不是疏忽，而是整个体系的承重墙——如果存在一种通用方法造出 `False` 的证据，那经由下面的爆炸原理，任何命题都能被"证明"，逻辑就塌了。`False` 只有消去规则，而且霸道得出奇：

```lean
-- 爆炸原理：从矛盾可以推出任何命题
example (h : False) : p := h.elim

-- absurd：手里同时有 p 和 ¬p 时，一步变出任何结论
example (hp : p) (hnp : ¬p) : q := absurd hp hnp
```

`absurd hp hnp` 的内部其实就是 `False.elim (hnp hp)`：先用矛盾假设组合出 `False`，再爆炸成想要的任何东西。策略模式下还有个更省事的 `contradiction`，它会自己在上下文里翻找一对互相矛盾的假设来关门。

至于 `→` 本身，第 9、10 章已经用透了：造它就是 `intro`（项风格是 `fun`），用它就是函数应用。值得单独一提的只有 `True`：唯一的作用是占位，造它用 `True.intro`，策略模式里 `trivial` 顺手关门。

最后是 `↔`（输入 `\iff`），它就是把两个方向的箭头捆在一起。造它用 `Iff.intro` 或匿名构造子，拆它用 `.mp`（modus ponens，正向）和 `.mpr`（modus ponens reverse，反向）：

```lean
theorem and_swap : p ∧ q ↔ q ∧ p :=
  ⟨fun h => ⟨h.right, h.left⟩,   -- mp：正向
   fun h => ⟨h.right, h.left⟩⟩   -- mpr：反向

-- 用一条 ↔：当成函数来调
example (h : p ∧ q) : q ∧ p := and_swap.mp h
```

策略风格里 `constructor` 会把 `↔` 目标拆成两个方向的子目标。来试一个更有内容的——逆否命题：

```
example : (p → q) ↔ (¬q → ¬p) := by
  constructor
  · intro hpq hnq hp
    exact hnq (hpq hp)      -- 正向：就是刚才证过的那一半
  · intro h hp
    sorry                   -- 反向：卡住了！
```

正向顺滑通过，反向却真的卡住了——不是技巧不够。手里有 `h : ¬q → ¬p` 和 `hp : p`，要变出 `q`。直觉上当然成立（q 若假，则 ¬q，则 ¬p，与 hp 矛盾），但"直觉上当然成立"恰恰暗用了一条规则：*q 要么真要么假*。构造性逻辑里这条不是白送的。我们把 `sorry` 留在这里，11.3 节回来收账。

# 11.2 量词
%%%
tag := "vol2-ch11-s4"
%%%



## 11.2.1 ∀：就是依赖函数类型，intro 一切
%%%
tag := "vol2-ch11-s5"
%%%



上一节有个反复出现的句式："造箭头就是 `intro`，用箭头就是函数应用。"如果我说 `∀` 也归这一句管，你会不会觉得我在偷懒？

不是偷懒，是真的。`∀ x : α, P x`（输入 `\forall`）在 Lean 里*不是一个新构造*，它就是依赖函数类型 `(x : α) → P x` 换了一件为命题准备的外衣。让 Lean 自己作证：

```lean
variable {α : Type} {P : α → Prop}

-- Iff.rfl 成立：两边定义相同，是同一样东西
example : (∀ x : α, P x) ↔ ((x : α) → P x) := Iff.rfl
```

补一个定义：普通函数 `α → β` 的返回类型 `β` 与输入无关，而依赖函数 `(x : α) → β x` 的返回类型*随输入而变*。这个概念现在摇身一变成了逻辑学里最常用的符号——"对所有 x，P x 成立"，无非就是一个函数：你给它任何一个 `x`，它交回一份 `P x` 的证据。这就是本书第二卷最大的秘密：*所谓证明论，不过是第一卷函数式编程的继续。* 你早就学会了 `∀`，只是当时它叫"函数"。

顿悟完毕，规则一句话说完：

- *造 `∀`*：任取一个 `x`，证出 `P x`。策略模式就是 `intro x`；项风格就是 `fun x => …`（λ 抽象）。
- *用 `∀`*：把具体的值喂进去。`h : ∀ x, P x` 遇上 `a : α`，`h a : P a`——就是函数应用。

```lean
variable {Q : α → Prop}

-- 项风格：两个 λ 抽象 + 一次应用
example (h : ∀ x, P x ∧ Q x) : ∀ y, P y :=
  fun y => (h y).left

-- 策略风格：intro 引入"任意一个"，h y 消去"对所有"
example (h : ∀ x, P x ∧ Q x) : ∀ y, P y := by
  intro y
  -- y : α ⊢ P y
  exact (h y).left
```

再体会一次"用 `∀` 就是函数应用"的威力。假设 `R` 是某种传递关系，`transR` 是"传递性"这条定理——它的类型就是一个 `∀` 命题，那么用它证明一条具体的传递链，不需要任何策略，连着调两次函数就行：

```lean
variable {R : α → α → Prop}
variable (transR : ∀ {x y z : α}, R x y → R y z → R x z)
variable (a b c : α) (hab : R a b) (hbc : R b c)

#check transR hab hbc   -- transR hab hbc : R a c
```

定理是函数，用定理是函数调用——数学家口中的"由传递性得 `R a c`"，在 Lean 里就是一次平平无奇的应用。

## 11.2.2 ∃：打包证据与拆包证据
%%%
tag := "vol2-ch11-s6"
%%%



`∀` 借了箭头的壳，`∃`（输入 `\ex`）则是一块真正的新积木，但直觉极其程序员：*它是个二元组*。`∃ x : α, P x` 的证据由两部分组成：一个具体的*见证* `w : α`，加上一份 `P w` 的证据。换句话说，`∃` 就是"带证据的返回值"。

造存在，用匿名构造子把两样东西打包：

```lean
-- 见证 1，证据是"1 > 0"的证明
example : ∃ x : Nat, x > 0 := ⟨1, Nat.zero_lt_succ 0⟩

-- 见证 y，证据是两份小于号打包——⟨⟩ 可以嵌套
example (x y z : Nat) (hxy : x < y) (hyz : y < z) : ∃ w, x < w ∧ w < z :=
  ⟨y, hxy, hyz⟩
```

拆存在，是本节要固化成肌肉记忆的套路。`h : ∃ x, P x` 的使用方式永远是：拆包，拿到一个*具体但匿名*的 `w` 和它的证据 `hw`，然后拿它们去干正事。策略模式里最顺手的拆包工具是 `obtain`：

```lean
example (h : ∃ x, P x ∧ Q x) : ∃ x, Q x ∧ P x := by
  -- 初始目标：h : ∃ x, P x ∧ Q x ⊢ ∃ x, Q x ∧ P x
  obtain ⟨w, hpw, hqw⟩ := h
  -- 拆包后：w : α, hpw : P w, hqw : Q w ⊢ ∃ x, Q x ∧ P x
  exact ⟨w, hqw, hpw⟩
```

把这两行背下来，它们覆盖了 90% 的 `∃` 使用场景：

> *证明 `∃` 用 `⟨见证, 证据⟩`；使用 `∃` 用 `obtain ⟨x, hx⟩ := h`。* 前者打包，后者拆包，拆出来的 `x` 和 `hx` 就是上下文里的普通变量和假设，该怎么用怎么用。

`obtain` 不是唯一选择。`cases` 也能拆（`∃` 只有一个构造子，所以只有一个分支），项风格里 `match` 直接模式匹配：

```lean
example (h : ∃ x, P x ∧ Q x) : ∃ x, Q x ∧ P x := by
  cases h with
  | intro w hw => exact ⟨w, hw.right, hw.left⟩

example (h : ∃ x, P x ∧ Q x) : ∃ x, Q x ∧ P x :=
  match h with
  | ⟨w, hpw, hqw⟩ => ⟨w, hqw, hpw⟩
```

三个版本产出同一个证明项，用哪个看手感。

拆包有一个重要限制，先打预防针：`obtain` 拆出的 `w` 只能活在证明里，*不能拿去算*。你不能写 `#eval` 一个从 `∃` 拆出来的值——因为 `∃ x, P x` 住在 `Prop` 里，第 9 章说的证明无关性规定了证明不携带计算内容，编译时会被整体擦除。"存在满足条件的 x"和"给你一个能拿在手里算的 x"是两回事，后者要用住在 `Type` 里的 `Subtype`，那是第 17 章的故事。

# 11.3 经典逻辑与排中律
%%%
tag := "vol2-ch11-s7"
%%%



## 11.3.1 Classical.em：什么时候可以"耍赖"
%%%
tag := "vol2-ch11-s8"
%%%



收账时间。11.1.2 我们卡在 `(¬q → ¬p) → (p → q)`：要把 `q` 造出来，需要知道"q 非真即假"，然后分情形——假的那支导出矛盾，真的那支直接交差。问题在于，构造性逻辑里 `q ∨ ¬q` *不是一个可以免费使用的命题*：按 11.1.1 的规则，证 `q ∨ ¬q` 要么 `Or.inl` 交出 `q` 的证据，要么 `Or.inr` 交出 `¬q` 的证据——而对一个任意的 `q`，两边我们都交不出。

这不是 Lean 的功能缺失，而是深思熟虑的设计。构造性逻辑坚持"说一个命题为真，就必须给出构造性证据"，这带来一个巨大的红利：*构造性证明本身就是算法*——从证明里可以提取出能运行的程序。代价就是排中律（`p ∨ ¬p`）、双重否定消去（`¬¬p → p`）、反证法这些"经典逻辑的日常"全部不再是定理。

好消息是：Lean 允许你按需购买这些规则，而且是*定理而不是新公理*。标准库的 `Classical` 命名空间下躺着排中律：

```lean
#check Classical.em   -- Classical.em (p : Prop) : p ∨ ¬p
```

有了它，双重否定消去（记作 dne）就是个分情形练习：

```lean
theorem dne {p : Prop} (h : ¬¬p) : p :=
  Or.elim (Classical.em p)
    (fun hp => hp)                 -- 情形一：p 成立，直接交差
    (fun hnp => absurd hnp h)      -- 情形二：¬p 与 ¬¬p 矛盾，爆炸
```

策略模式下有两件更称手的兵器。`by_cases` 把"分真假两种情形"压缩成一行：

```lean
-- 11.1.2 卡壳的那道题，现在收账
example : (¬q → ¬p) → (p → q) := by
  intro h hp
  by_cases hq : q
  -- 拆出两个子目标：一个上下文里多了 hq : q，另一个多了 hq : ¬q
  · exact hq                        -- q 为真，直接交差
  · exact absurd hp (h hq)          -- q 为假：h hq : ¬p，与 hp 矛盾，爆炸
```

反证法用的是 `Classical.byContradiction`：它的类型是 `(¬p → False) → p`，意思是"从'p 不成立能推出矛盾'，换你一份 p 的证据"——这正是数学家写"假设结论不成立"时干的事。用 `apply` 把它套到目标上，目标就从 `p` 变成 `¬p → False`：

```lean
example {p : Prop} (h : ¬¬p) : p := by
  apply Classical.byContradiction
  -- 目标变成：h : ¬¬p ⊢ ¬p → False
  intro hnp
  -- hnp : ¬p ⊢ False
  exact h hnp
```

（如果你以后用 Mathlib，那里有一个更顺手的 `by_contra` 策略，一行搞定同样的事——它需在 Mathlib 项目中运行，核心库里就是上面这个写法。）

现在坦白一个能帮你破除神秘感的事实：`Classical.em` 并不是一条新增的基础公理。Lean 的核心只有寥寥几条公理，排中律是用其中的*选择公理 `Classical.choice`* 推导出来的*定理*——这个推导在逻辑史上叫 Diaconescu 定理，大意是：有了选择公理，就能为任意命题 `p` 构造出两个集合，迫使"p 为真"与"p 为假"必居其一。官方教程 TPiL4 的最后一章给出了完整推导。你可以亲自审计：

```lean
#print axioms Classical.em
-- 'Classical.em' depends on axioms: [propext, Classical.choice, Quot.sound]
```

输出里就是那老三样（命题外延、选择公理、商类型良定义），没有"排中律公理"这种东西。`by_cases`、`Classical.byContradiction` 追根溯源也都回到 `Classical.em`，进而回到 `Classical.choice`。

那这个"外挂"什么时候该开？给两条务实建议。第一，*默认不开*：命题逻辑、量词搬运用构造性规则就够了，能构造地证出来的定理更强（它附赠算法）。第二，*开了不心虚*：经典逻辑在 Lean 里是完全合法、与构造性部分兼容的，数学实践中大量定理离不开它。养成用 `#print axioms 定理名` 自查的习惯——输出出现 `sorryAx` 说明证明有洞（残留了 `sorry`），出现 `Classical.choice` 只是说明你用了经典推理，这在正经数学里稀松平常。

# 动手试试
%%%
tag := "vol2-ch11-s9"
%%%



1. *（模仿）分配律的另一半。* 正文里我们证过 `p ∨ q → q ∨ p` 的交换律。现在证明析取对合取的分配律的一个方向：`(p ∧ q) ∨ (p ∧ r) → p ∧ (q ∨ r)`。提示：`cases` 拆外层的 `∨`，两个分支里都是先拆 `∧` 再分别 `constructor`；项风格用 `Or.elim` 套 `⟨⟩` 也很短。
2. *（创造）柯里化的逻辑版。* 第一卷学过柯里化：`α × β → γ` 和 `α → β → γ` 可以互转。证明它在命题世界的孪生兄弟：`(p ∧ q → r) ↔ (p → q → r)`。提示：`constructor` 后两个方向都是三连 `intro` 加一个 `exact`；其中一个方向需要先把两份证据用 `⟨_, _⟩` 打包成 `p ∧ q` 再喂给假设。
3. *（套路固化）存在即搬运。* 证明 `(∃ x, P x) → (∀ x, P x → Q x) → ∃ x, Q x`——"有个东西满足 P"加上"P 的东西都满足 Q"，推出"有个东西满足 Q"。提示：`intro` 两个假设，`obtain ⟨w, hw⟩ := h` 拆包存在，然后想想 `∀` 假设该喂给谁。
4. *（破坏式）读懂两条报错。* (a) 写 `example (h : p ∧ q) : p ∨ q := h`，编译，解释报错为什么强调"期望的类型"与"实际的类型"——`∧` 的证据为什么不能直接当 `∨` 用？(b) 写 `example (h : p ∧ q) : p := by cases h with | inl hp => exact hp`，读报错并回答：`cases` 为什么抱怨分支名 `inl`？`∧` 和 `∨` 的构造子个数有何不同？
5. *（辨析）这条需要排中律吗？* 证明 `¬(p ∧ ¬p)`，并且*不许用* `Classical` 下的任何东西。提示：目标是一个 `¬`，回忆 11.1.2——`¬` 展开就是箭头，`intro` 之后手里会有什么？

## 参考解答
%%%
tag := "vol2-ch11-s10"
%%%



*练习 1：*

```lean
-- 策略风格
example (h : (p ∧ q) ∨ (p ∧ r)) : p ∧ (q ∨ r) := by
  cases h with
  | inl hpq => exact ⟨hpq.left, Or.inl hpq.right⟩
  | inr hpr => exact ⟨hpr.left, Or.inr hpr.right⟩

-- 项风格：Or.elim 的两个分支各是一个打包函数
example (h : (p ∧ q) ∨ (p ∧ r)) : p ∧ (q ∨ r) :=
  Or.elim h
    (fun hpq => ⟨hpq.left, Or.inl hpq.right⟩)
    (fun hpr => ⟨hpr.left, Or.inr hpr.right⟩)
```

*练习 2：*

```lean
example : (p ∧ q → r) ↔ (p → q → r) := by
  constructor
  · intro h hp hq
    exact h ⟨hp, hq⟩        -- 两份证据打包成 p ∧ q，喂给 h
  · intro h hpq
    exact h hpq.left hpq.right   -- 柯里化版本直接分两次调用
```

和第 3 章学的柯里化对比着看：代码形状一模一样，只是 `×` 换成了 `∧`。这不是巧合——Curry-Howard 对应里，它们本来就是同一条定理的两个化身。

*练习 3：*

```lean
example (h : ∃ x, P x) (hpq : ∀ x, P x → Q x) : ∃ x, Q x := by
  obtain ⟨w, hw⟩ := h     -- 拆包：w 是那个"存在的东西"，hw : P w
  exact ⟨w, hpq w hw⟩     -- 打包：同一个 w 当见证，∀ 假设依次喂 w 和 hw
```

*练习 4：* (a) 报错是 "Type mismatch: `h` has type `p ∧ q` but is expected to have type `p ∨ q`"。`h` 同时握着两边的证据，而 `p ∨ q` 要求亮明一边——从 `∧` 到 `∨` 必须经过一步显式的构造（`Or.inl h.left`），`exact` 不会替你猜。(b) 报错是 "Invalid alternative name `inl`: Expected `intro`"（无效的分支名，期望的是 `intro`）。`cases` 要求分支名对应构造子：`∨` 有两个构造子 `inl`、`inr`，所以要分两种情形；`∧` 只有 `intro` 一个构造子，写 `inl` 自然查无此人。构造子的个数，决定了 `cases` 分支的个数——这正是"归纳类型"三个字在证明里的回声。

*练习 5：*

```lean
example : ¬(p ∧ ¬p) := by
  intro h
  -- h : p ∧ ¬p ⊢ False
  exact h.right h.left    -- ¬p 是 p → False，把 h.left 喂进去
```

不需要排中律！`¬X` 类目标的构造性证明往往比看起来容易：它只要"假设 X 成立会出矛盾"，这是纯粹的箭头搬运。只有当你需要*正向*地造出 `p` 本身（而不是造出矛盾）时，经典逻辑才可能登场——11.3 的 `(¬q → ¬p) → (p → q)` 就是对照组。

# 本章小结
%%%
tag := "vol2-ch11-s11"
%%%



- 每个联结词学两个方向：引入（怎么造证据）与消去（怎么拆证据）；证题就是在这两列规则间来回切换。
- `∧` 造用 `⟨_, _⟩`、拆用 `.left/.right` 或 `cases`；`∨` 造必须亮明选边（`Or.inl/Or.inr`）、拆必须分情形。
- `¬p` 就是 `p → False`，蹭箭头的规则；`False` 没有引入规则，消去它（`absurd`/`False.elim`）可推出一切。
- `∀` 就是依赖函数类型：造它是 `intro`（λ 抽象），用它是函数应用——第二卷是第一卷的延续。
- `∃` 是"带证据的二元组"：证它用 `⟨见证, 证据⟩`，用它用 `obtain ⟨x, hx⟩ := h`。
- Lean 默认构造性；排中律 `Classical.em`（以及 `by_cases`、`Classical.byContradiction`）是由选择公理推出的定理而非新公理，用 `#print axioms` 随时审计。

# 下一站
%%%
tag := "vol2-ch11-s12"
%%%



有了联结词和量词，逻辑命题的"词汇表"就齐了——但有一种命题我们还没正经对付过：等式。下一章专攻等式推理：`rw` 做查找替换、`calc` 写链条推导，并用数学归纳法证出本书第一个真正的数学定理。心急想直接看自动化大发神威的读者，可以先翻到第 13 章，但建议至少亲手推完第 12 章的前两节再享受自动挡。

```lean
end ChVol2Ch11
```
