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

#doc (Manual) "第9章 命题即类型：证明是程序" =>

%%%
tag := "ch-09"
file := "ch-09"
%%%

```lean
namespace ChVol2Ch09
```

> *本章地图*
>
> - *前置章节*：第 4、5 章（归纳类型与模式匹配）和第 6 章（多态与宇宙）。如果你跳过了它们，只需要知道三件事：`inductive` 用来定义数据类型、`match` 按构造子拆数据、`{α : Type}` 是一个隐式的类型参数。
> - *你将学到*：为什么说"命题就是类型、证明就是程序"；`Prop` 宇宙和 `Type` 宇宙为什么要分家；用 `theorem` 加 `fun`/`have`/`show` 手写你的第一批证明项（proof term）；以及 Lean 为什么根本不在乎你交上来的是哪一份证明。
> - *预计阅读时间*：约 45 分钟。

先做一个思想实验。回忆第 4、5 章，我们给表达式树写过一个求值函数，原样重印在这里（跳过前两章的读者也能看懂）：

```lean
inductive Expr where
  | num : Nat → Expr
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | times : Expr → Expr → Expr
  deriving Repr

def eval : Expr → Nat
  | .num n => n
  | .plus a b => eval a + eval b
  | .minus a b => eval a - eval b
  | .times a b => eval a * eval b

#eval eval (.plus (.num 2) (.num 3))   -- 输出：5
```

现在看另一个东西——这一章的主角，一个"证明"：

```lean
theorem idProp {p : Prop} : p → p :=
  fun hp => hp

#check idProp                  -- idProp {p : Prop} : p → p
#check idProp (p := 2 + 2 = 4) -- idProp : 2 + 2 = 4 → 2 + 2 = 4
```

把两段代码并排盯着看十秒。`eval` 是一个项，它的类型是 `Expr → Nat`；`idProp` 也是一个项，它的类型是 `p → p`。`eval` 用模式匹配构造，`idProp` 用 `fun` 构造。`#eval` 能对前者求值，`#check` 能看后者的类型——语法、类型检查、推断规则，全是同一套机器。区别只有一个：前者我们管它叫"程序"，后者我们管它叫"证明"。

这不是巧合，也不是 Lean 的发明者偷懒复用了语法。这是二十世纪逻辑学最深刻的发现之一：*证明和程序本来就是同一种东西*。这一章我们就把这个对应关系拆开看，并且亲手写下第一批证明。

# 9.1 Curry-Howard 对应
%%%
tag := "vol2-ch09-s1"
%%%



## 9.1.1 一张对照表打通两个世界
%%%
tag := "vol2-ch09-s2"
%%%



先回答一个具体的问题：命题"如果 p 成立，那么 q 成立"在 Lean 里怎么写？答案是 `p → q`——你已经认识的这个箭头，函数类型的那个箭头。

为什么敢这么写？想一想"证明 `p → q`"是什么意思：它意味着*给你一份 p 的证据，你能交出一份 q 的证据*。而"写一个类型为 `α → β` 的函数"是什么意思？给你一个 `α` 类型的值，你能交出一个 `β` 类型的值。把"值"换成"证据"，两句话逐字重合。蕴涵的引入规则（假设 p，推出 q，结论 p → q）就是 λ 抽象；蕴涵的消去规则（有 p → q，又有 p，得 q）就是函数应用。

这个对应可以一直推下去，逻辑学家叫它 Curry-Howard 对应（Curry-Howard correspondence）。我们把目前见过的零件列成一张表：

:::table +header
*
  * 编程世界
  * 逻辑世界
*
  * 类型 `α : Type`
  * 命题 `p : Prop`
*
  * 程序 `t : α`
  * 证明 `h : p`
*
  * 函数类型 `α → β`
  * 蕴涵 `p → q`
*
  * 积类型 `α × β`
  * 合取 `p ∧ q`（p 且 q）
*
  * 和类型 `Sum α β`
  * 析取 `p ∨ q`（p 或 q）
*
  * 单元类型 `Unit`
  * 真命题 `True`
*
  * 空类型 `Empty`
  * 假命题 `False`
*
  * 递归函数
  * 归纳证明（第 12 章见）
:::

逐行读一遍这张表。积类型 `α × β` 的值是一对 `(a, b)`——要同时拿出 `α` 和 `β` 各一个；合取 `p ∧ q` 的证明也是一对：p 的证据和 q 的证据，缺一个都交不出来。和类型 `Sum α β` 的值是 `.inl a` 或 `.inr b`，二选一；析取 `p ∨ q` 的证明同样只需要站一边，但必须在证明里写明你站哪边。最妙的是最后一对：`Empty` 是没有任何构造子的类型，你永远造不出它的值；`False` 是没有任何证明的命题，你永远证不出它——而一旦你手里出现 `Empty` 的值（或 `False` 的证明），说明上下文已经矛盾，`Empty.elim` 能让你"证明"任何东西，这就是逻辑里的爆炸原理。每行都不是牵强类比，而是同一套类型论规则的两个读法。

口说无凭，写代码验证。把"交换律"在两个世界里各写一遍：

```lean
variable (p q : Prop)

-- 编程世界：交换积类型的两个分量
def prodSwap {α β : Type} (x : α × β) : β × α := (x.2, x.1)

-- 逻辑世界：交换合取的两个 conjunct——代码形状一模一样
theorem andSwap (h : p ∧ q) : q ∧ p := ⟨h.right, h.left⟩

-- 编程世界：交换和类型的左右
def sumSwap {α β : Type} : Sum α β → Sum β α
  | .inl a => .inr a
  | .inr b => .inl b

-- 逻辑世界：交换析取的左右——连模式匹配都一样
theorem orSwap : p ∨ q → q ∨ p
  | .inl hp => .inr hp
  | .inr hq => .inl hq

-- 爆炸原理的两个版本
def emptyAbsurd {α : Type} (h : Empty) : α := Empty.elim h
theorem absurdity (h : False) : p := False.elim h
```

`⟨h.right, h.left⟩` 里的尖括号是匿名构造子记号：`p ∧ q` 只有一个构造子，Lean 知道你要造它，不用写全名。注意 `orSwap` 和 `sumSwap` 连缩进都逐行相同——这不是我们刻意对齐的，是它们本来就是同一个程序。

当然要诚实：这张表有边界。它对应的是*构造性逻辑*——在这个世界里，"p 或 ¬p 总有一个成立"是*不能*随便用的，因为给你一个任意命题，你未必构造得出它哪一边的证据。想要排中律，得额外请公理出山，9.3 节会预告这件事。

## 9.1.2 Prop 与 Type 的分家：为什么证明世界要单独一个宇宙
%%%
tag := "vol2-ch09-s3"
%%%



既然命题就是类型，为什么还要发明一个 `Prop`，直接让命题住在 `Type` 里不行吗？先看实测：

```lean
#check Prop     -- Prop : Type
#check Type     -- Type : Type 1
#check Type 1   -- Type 1 : Type 2
```

第 6 章我们见过宇宙的套娃：`Type` 住在 `Type 1` 里，避免"所有类型的类型包含它自己"这种罗素悖论式的麻烦。现在套娃最底下多了一层：`Prop` 是所有命题的家，而它本身住在 `Type` 里。更准确地说，`Prop` 是 `Sort 0` 的语法糖，`Type u` 是 `Sort (u + 1)` 的语法糖——宇宙编号从 `Prop` 这层地下室开始往上盖。

分家的第一个理由很实际：*证明不该参与计算*。`Nat → Nat` 的函数会被编译、被执行；而 `2 + 2 = 4` 的证明只是"验收单"，程序跑起来后没人需要它，编译器可以把它整个擦除。把证明隔离进 `Prop`，擦除才有明确的边界。

第二个理由更微妙，看一组对比实验：

```lean
variable (p q : Prop)

#check p → q → p ∧ q               -- p → q → p ∧ q : Prop
#check ∀ n : Nat, n + 0 = n        -- ∀ (n : Nat), n + 0 = n : Prop
#check Nat → Nat                   -- Nat → Nat : Type
#check ∀ α : Type, ∀ a : α, a = a  -- ∀ (α : Type) (a : α), a = a : Prop
```

最后一行值得停一下：我们对*整个 `Type` 宇宙*里的所有类型做了量化，按 `Type` 世界的规矩，涉及 `Type` 的东西该升级到 `Type 1`（试试 `#check ∀ α : Type, α → α`，输出是 `Type 1`）。可这个式子仍然是 `Prop`。规则是：只要箭头右边落在 `Prop`，无论左边量化多大的东西，整体都留在 `Prop`——官方手册把这叫做 `Prop` 的非直谓性（impredicativity），背后的宇宙运算叫 `imax`。直觉上可以这样记：命题只负责"真不真"，不负责装东西，所以它永远只占地下室那一格，不会因为你谈论的对象很大就被挤上楼。第一次看会晕，正常；`imax` 的精确规则现在不必背，用到时编译器会替你算。

# 9.2 写出第一个证明
%%%
tag := "vol2-ch09-s4"
%%%



## 9.2.1 theorem：一个改了名字的 def
%%%
tag := "vol2-ch09-s5"
%%%



提问：既然证明是程序，那"写一个证明"用的关键字是什么？答案是 `theorem`——而它骨子里就是 `def`。声明一个定理，就是定义一个类型为某个命题的项。区别只在待遇上：`theorem` 定义的项被标记为不可约（irreducible），Lean 检查别的证明时不会展开它的内容，反正内容也不重要（9.3 节说为什么）。

写证明有两种摆法。假设（hypothesis）可以写在冒号右边，也可以移到左边：

```lean
variable {p q r : Prop}

-- 摆法一：命题全在冒号右边，证明项是一个 λ
theorem t1 : p → q → p :=
  fun hp _hq => hp

-- 摆法二：假设移到冒号左边，像函数的参数
theorem t1' (hp : p) (_hq : q) : p := hp

#check t1   -- t1 {p q : Prop} : p → q → p
```

两种写法产出的东西完全等价，看心情选用。注意 `t1` 的证明体：`fun hp _hq => hp`——它收两份证据，扔掉第二份，交出第一份。"p → q → p" 之所以成立，恰恰因为我们*可以无视* q。名字前的下划线是在告诉 Lean（和读者）：这个假设我故意不用。

定理既然是函数，就能被应用。这是项风格证明里最顺手的招式——把已证的定理当积木：

```lean
-- 假言三段论：证明项就是函数复合
theorem trans3 (h₁ : q → r) (h₂ : p → q) : p → r :=
  fun h₃ =>
  show r from h₁ (h₂ h₃)
```

`show r from ...` 不改变任何东西，只是把"我这里要交出的是 `r`"写出来给人看（也给 Lean 一个核对的机会）。项风格的证明越长，你越会感激 `show`。和它配套的还有 `have`，用来交代中间步骤：

```lean
theorem withHave (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left    -- 先从合取里拆出 p 的证据
  have hq : q := h.right   -- 再拆出 q 的证据
  show q ∧ p from ⟨hq, hp⟩ -- 按新顺序装回去
```

`fun` 引入假设、`have` 记录中间结论、`show` 标明当前要交什么——这三件工具就是项风格证明的全部脚手架。整个证明读下来像一段带注释的推导，每一步的类型都摆在明面上。

## 9.2.2 小试牛刀：三个一分钟命题
%%%
tag := "vol2-ch09-s6"
%%%



在继续之前，打开 VS Code，把下面三个命题各证一遍。别往下看答案，先自己写——这三个的证明体都不超过一行：

```
variable {p q : Prop}

theorem ex1 : p → p := sorry               -- 如果 p 成立，那么 p 成立
theorem ex2 : q → p → p := sorry           -- 如果 q 成立，那么（如果 p 成立，那么 p 成立）
theorem ex3 (h : p ∧ q) : p := sorry       -- 如果 p 且 q 成立，那么 p 成立
```

`sorry` 是 Lean 的"占位符"：它假装证明存在，让文件通过编译，同时在 Infoview 里挂上"declaration uses 'sorry'"的警告——写证明时用它搭骨架，交付前必须清零。参考解答：`ex1` 是 `fun hp => hp`；`ex2` 是 `fun _hq hp => hp`；`ex3` 是 `h.left`。写对了的话，每个 `sorry` 换成答案后警告消失，世界安静。

# 9.3 证明的"不可破坏性"
%%%
tag := "vol2-ch09-s7"
%%%



## 9.3.1 证明无关性：Lean 不在乎你用哪份证明
%%%
tag := "vol2-ch09-s8"
%%%



问一个听起来很奇怪的问题：同一个命题的两份证明，相等吗？在编程世界里这问题显然有意义——`prodSwap` 和别的交换函数可以是不同的程序，行为可能不同。但在证明世界里，Lean 的回答是：*必然相等，而且是定义上的相等，连证都不用证*：

```lean
variable {p : Prop}

example (h₁ h₂ : p) : h₁ = h₂ := rfl
```

`rfl` 是自反性证明，只在两边定义相等时有效。它能通过，说明内核从一开始就把同一命题的任意两份证明视为同一个东西。这条规则叫证明无关性（proof irrelevance）。

打个比方：证明像快递的签收记录。系统只关心"签收了吗"，至于快递走的是空运还是陆运、谁开的车，签收单一概不记。`h : p` 只断言"p 为真"，不携带"怎么真的"的任何信息。这个比喻失效的地方在于：现实中的签收单好歹有张纸，而 Lean 的证明在编译后连纸都不留——`Prop` 里的东西会被整个擦除，不进可执行文件。

证明无关性解释了前面埋的两个伏笔。为什么 `theorem` 体不可约？因为反正内容无关紧要，展开它是浪费，不展开还能让 Lean 并行检查多个证明。为什么不能对 `p ∨ q` 的证明做模式匹配、然后*返回数据*？因为证明不保证留着"站哪边"的信息可供计算消费——想从存在性结论里提取数据，请走住在 `Type` 里的类型，那是第 17 章的故事。

最后留一个脚注式的预告，细节第 13 章再展开。Lean 核心逻辑之外，标准库只加了三个公理：`propext`（互相蕴涵的命题相等）、`Quot.sound`（商类型的良定义性）、`Classical.choice`（选择公理，经典逻辑的排中律由它推出）。你可以随时审计一个定理的"配料表"：

```lean
open Classical in
theorem em' (p : Prop) : p ∨ ¬p := em p

#print axioms em'
-- 输出：'em'' depends on axioms: [propext, Classical.choice, Quot.sound]

theorem andComm {p q : Prop} : p ∧ q ↔ q ∧ p :=
  ⟨fun h => ⟨h.right, h.left⟩, fun h => ⟨h.right, h.left⟩⟩

#print axioms andComm
-- 输出：'andComm' does not depend on any axioms
```

排中律动用了全部三个公理，而 `andComm` 干干净净。养成 `#print axioms` 的习惯：如果输出里出现 `sorryAx`，说明证明里残留着 `sorry`——这是审稿人和未来的你都想第一时间知道的事。

# 动手试试
%%%
tag := "vol2-ch09-s9"
%%%



1. *模仿*：证明 `theorem keepLeft {p q : Prop} : p → q → p`，不许看 9.2 节的 `t1`，凭手感写。写完用 `#check keepLeft` 确认类型。
2. *破坏式练习*：在文件里写 `theorem bad {p q : Prop} : p → q := fun hp => hp`，编译。Lean 会报：
```
   Type mismatch
     hp
   has type
     p
   but is expected to have type
     q
```
   逐行读这条错误：你承诺交出 `q` 的证据，却只交出了 `p` 的。再回答一个更本质的问题——为什么这个命题*本来就不该*证出来？（提示：给 `p`、`q` 各代入一个具体命题试试，比如 `p` 代入 `True`、`q` 代入 `False`。）
3. *创造*：证明 `theorem andToOr {p q : Prop} (h : p ∧ q) : p ∨ q`。需要选对 `Or` 的构造子（`Or.inl` 或 `Or.inr`），从合取里拆出对应的那份证据。
4. *挑战*：不用 `show` 和 `have`，只用一个 `fun`，证明 `theorem comp3 {p q r : Prop} (h₁ : p → q) (h₂ : q → r) : p → r`。然后加上 `show`，体会可读性差别。

# 参考解答
%%%
tag := "vol2-ch09-s10"
%%%



```lean
variable {p q r : Prop}

-- 第 1 题
theorem keepLeft : p → q → p := fun hp _hq => hp

-- 第 2 题：代入 p := True、q := False 后，命题变成 True → False，
-- 而 False 没有证明，所以这个函数造不出来。类型系统替逻辑把了关。

-- 第 3 题（两种站边都行）
theorem andToOr (h : p ∧ q) : p ∨ q := Or.inl h.left
-- theorem andToOr (h : p ∧ q) : p ∨ q := Or.inr h.right

-- 第 4 题
theorem comp3 (h₁ : p → q) (h₂ : q → r) : p → r :=
  fun hp => h₂ (h₁ hp)
```


# 本章小结
%%%
tag := "vol2-ch09-s11"
%%%



- Curry-Howard 对应：命题是类型，证明是项。`→` 同时是函数类型和蕴涵，`×` 对应 `∧`，`Sum` 对应 `∨`，`Empty` 对应 `False`，`Unit` 对应 `True`。
- `Prop` 是宇宙的地下室（`Sort 0`），与 `Type` 分家是为了让证明可擦除，以及让任意大量化的命题仍留在 `Prop`（非直谓性）。
- `theorem` 就是标了不可约的 `def`；证明一个定理就是构造一个该命题类型的项。
- 项风格三件套：`fun` 引入假设、`have` 记中间步骤、`show` 标明交付物。
- 证明无关性：同一命题的证明都定义相等，`#print axioms` 随时审计定理依赖了哪些公理。

# 下一站
%%%
tag := "vol2-ch09-s12"
%%%



这一章的证明全是手写证明项——小命题还行，命题一大，`fun` 套 `fun` 的嵌套会让你怀念 IDE 的自动补全。手写证明项有点像不用编辑器直接写汇编：每一步都对，但没有一个人类该受这份罪。下一章我们进入策略（tactic）模式：用 `intro`、`exact`、`apply` 这些策略一步步搭证明，让 Infoview 实时告诉你"手里有什么、还差什么"——那是现代定理证明的 IDE 级体验。想直接跳到自动化绝招（`simp`、`omega`）的读者，可以先翻第 13 章，但建议至少在第 10 章学会读目标（goal）状态再去。

```lean
end ChVol2Ch09
```
