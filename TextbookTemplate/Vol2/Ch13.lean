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

#doc (Manual) "第13章 自动化：让 Lean 替你搬砖" =>

%%%
tag := "ch-13"
file := "ch-13"
%%%

```lean
namespace ChVol2Ch13
```

> *本章地图*
> - *前置章节*：第 12 章（等式推理与归纳）。如果你跳过了它，只需要知道：`rw [h]` 是用等式 `h` 做查找替换，`induction` 按构造子拆分目标并白送归纳假设 `ih`，第 12 章末尾我们用两条辅助引理加一次归纳，手动证完了加法交换律。
> - *你将学到*：`simp` 化简引擎的工作方式、`@[simp]` 属性与命名约定、什么时候不该用 `simp`；`decide` 一族（含 `native_decide` 与它的信任成本）；`omega` 这个线性算术终结者；以及 `ring`、`linarith`、`norm_num`、`aesop` 这几位来自 Mathlib 的外援——先混个脸熟。
> - *预计阅读时间*：约 40 分钟（含练习）。

先做一个小仪式。第 12 章我们为了 `n + m = m + n` 重新发明了加法、证了两块垫脚石、写了一整个归纳证明。现在把同样的话再说一遍，这次用自动挡：

```lean
example (n m : Nat) : n + m = m + n := by omega
```

一行，编译通过。顺手做一次第 12 章学会的体检，`#print axioms` 显示它依赖 `[propext, Quot.sound]`——自动挡拼出的证明项用到了标准库策略里的常规公理，不像你那份手工证明一尘不染。这是 Lean 世界的标准配置，工程上完全不必紧张；但它提醒我们：自动挡不是魔法，只是别人替你写好的证明项。第一次看到这个一行证明时会感到一丝被背叛——那一整节的汗流浃背算什么？算学费。这一章的目的不是宣布手动证明白学了，而是让你看清自动挡的仪表盘：`simp`、`decide`、`omega` 是三个性格迥异的工人，各自承包一片领地，出了领地立刻罢工。有意思的是，上面这个定理换成 `simp` 反而吃闭门羹：

```
example (n m : Nat) : n + m = m + n := by simp
-- 错误：`simp` made no progress
```

为什么化简引擎对交换律无动于衷，而 `omega` 一口吞下？这正是本章要回答的问题。我们按领地一块块来。

# 13.1 simp：化简引擎
%%%
tag := "vol2-ch13-s1"
%%%



## 13.1.1 工作方式、`@[simp]` 属性，以及它的边界
%%%
tag := "vol2-ch13-s2"
%%%



先看一个手工证明会让人烦躁的目标：

```lean
example (x y z : Nat) : (x + 0) * (0 + y * 1 + z * 0) = x * y := by simp
```

手工证它要连着用 `Nat.add_zero`、`Nat.zero_add`、`Nat.mul_one`、`Nat.mul_zero`、`Nat.add_zero` 各改一遍——五步 `rw`，每步前还得翻库找引理名。`simp` 一秒关门，因为这五条引理全是它工具箱里的标配。

`simp` 的比喻：它是一台装了一抽屉"化简规则"的改写机。抽屉里每张卡片是一条标了 `@[simp]` 属性的定理，左半边是"查找词"，右半边是"替换词"。它对着你的目标反复扫描：看到哪张卡片的查找词命中，就换成替换词，换完全抽屉再扫一遍，直到没有卡片命中（目标化到*范式*）或目标直接关门。比喻在哪里失效：第一，方向永远是卡片左端换成右端，绝不逆行，所以卡片的写法约定俗成是"左边复杂、右边简单"——`Nat.add_zero : n + 0 = n` 把式子磨短，反过来写就会越磨越长；第二，对交换律这种"左右一样复杂"的卡片，机器内部会做有序重写（只在能让项按内部顺序变小时才换），防止 `n + m → m + n → n + m` 死循环。

看一眼抽屉里卡片的名字，命名约定一目了然：

```lean
#check @Nat.add_zero      -- n + 0 = n
#check @Nat.zero_add      -- 0 + n = n
#check @List.append_nil   -- xs ++ [] = xs
#check @List.append_assoc -- (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
```

函数名打头、性质殿后，成对的两个方向都备齐（`add_zero` 与 `zero_add`）。你在第 12 章亲手证过的 `add_zero`，和标准库里这条地位完全平等——区别只是人家被标了 `@[simp]`，进了抽屉。

你自己也可以造卡片。定义一个函数，配一条"展开规则"标上 `@[simp]`，化简引擎从此认识它：

```lean
/-- 我们的小函数：把自己加两遍 -/
def myDouble (n : Nat) : Nat := n + n

/-- 打 @[simp] 标签：以后 simp 见到 myDouble 就展开成 n + n -/
@[simp] theorem myDouble_eq (n : Nat) : myDouble n = n + n := rfl

example : myDouble (myDouble 1) = 4 := by simp
-- simp 连续展开两层 myDouble，再把 1+1、2+2 这些数字算掉，关门
```

注意 `myDouble_eq` 本身用 `rfl` 就证完了——展开定义本来就是定义相等；`@[simp]` 的价值不在证明里，而在把它登记进化简机的抽屉。

抽屉之外还有临时加料的写法。没进抽屉的等式（比如你的局部假设）可以当场递给它：

```lean
example (f : Nat → Nat) (k : Nat) (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  simp [h₁, h₂]
  -- h₂ 把 k 换成 0，h₁ 再把 f 0 换成 0
```

想化简的不是目标而是假设，加 `at`（和 `rw ... at` 同一套语法）；想让上下文中所有假设都参与重写，用 `simp [*]`；想*只用*你点名的几张卡片、不碰默认抽屉，用 `simp only`：

```lean
example (a b : Nat) (h : a + 0 = b) : a = b := by
  simp at h      -- h 现在是 a = b
  exact h

example (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]
```

还有一个排障利器 `simp?`：让化简机干完活后自报用了哪些卡片，输出形如 `Try this: simp only [Nat.add_zero, Nat.add_left_cancel_iff]`，你可以把建议抄回去替换裸 `simp`。为什么值得抄？因为默认抽屉的内容随库版本浮动，今天能关门的 `simp` 明天可能留下残局；`simp only` 把依赖锁定在你点名的引理上，脚本的寿命立刻变长。严肃的库代码里收尾化简大多这么写。

什么时候*不该*用 `simp`？三种情况记住：

1. *目标要的是"构造"而不是"化简"。* 证 `∃ x, p x` 要交出见证，证 `q ∨ r` 要选边站队——`simp` 只会替换，不会构造，对这种目标它最多帮你化简一下 `p` 的形状，然后原地站着。
2. *交换律、结合律这类"不更简单"的引理不在默认抽屉里*，所以开场那个 `n + m = m + n` 它碰都不碰（报 `simp made no progress`，意思是"我一张卡片都没用上"）。硬塞给它 `simp [Nat.add_comm]` 也能混过去，但那是取巧，方向不受你控制；等式两边只是换个顺序时，更体面的工具是 `omega` 或 `rw`。
3. *大证明中段慎用裸 `simp` 收尾。* 它化到一半留下的残局形状可能比你原来的目标更难认，而且随版本漂移。要么 `simp only` 锁定，要么化简完立刻看清目标再走。

最后一条警告反过来说同样成立：*`simp` 能关掉的证明不要硬拆*。看到有人把 `x + 0 = x` 拆成三步 `rw`，就像看到有人用记事本写网页——不是不行，是没这个必要。手动挡的手感是留到自动挡抛锚时自救用的，不是日常代步工具。

## 13.1.2 decide / decide!：能算的就别证
%%%
tag := "vol2-ch13-s3"
%%%



换个问题开场。`2 + 3 = 5` 你在第 12 章用 `rfl` 证过——按定义展开两边相等，白送。那这些呢：列表 `[1, 2, 3]` 里有 3 吗？12 能被 5 整除吗？前 10 个自然数都小于 10 吗？它们有个共同点：*拿笔算一下就有答案*，没有需要"推理"的成分。对这类命题，连 `rfl` 都是多余的客套：

```lean
example : 2 + 3 = 5 := by decide
example : 7 % 3 = 1 := by decide
example : 3 ∈ [1, 2, 3] := by decide
example : ¬ (5 ∣ 12) := by decide
example : Bool.true && Bool.false = Bool.false := by decide
example : (List.range 10).all (fun n => n < 10) := by decide   -- 有限范围内的全称检查
```

`decide` 的原理一句话：命题 `p` 如果有 `Decidable` 实例（第 6 章讲过的类型类机制，意思是"存在一个能算出 `p` 真假的程序"），`decide` 就把这个判定程序跑出来——结果是 `isTrue`，证明完毕；结果是 `isFalse`，它会直说：

```
example : 1 ≠ 1 := by decide
-- 错误：Tactic `decide` proved that the proposition
--   1 ≠ 1
-- is false
```

注意这条报错的价值：它不只是"我没证出来"，而是"我证出了它是假的"——你的定理写错了，不是证明技巧不够。两类失败要分清。另一类失败是命题里住着自由变量：

```
example (n : Nat) : n + 0 = n := by decide
-- 错误：Expected type must not contain free variables
--   n + 0 = n
```

`n` 是任意自然数，"任意"没法穷举，判定程序无从下手——这是推理的地盘（`simp` 或 `omega` 一秒的事），不是计算的地盘。`decide` 的领地边界就刻在这条报错里：*具体的、有限的、可判定的*。

领地内还有个内伤：计算量。`decide` 的证明项最终要过内核这关，规模一大就喘不上气：

```
example : (List.range 500).length = 500 := by decide
-- 错误：maximum recursion depth has been reached
```

才 500 个元素就撞了递归深度上限。救场的是同族的 `native_decide`：它把判定程序*编译成机器码*再跑，速度是另一个物种：

```lean
example : (List.range 500).length = 500 := by native_decide   -- 轻松通过

theorem t_dec : (List.range 100).all (fun n => n < 100) := by decide
theorem t_nat : (List.range 100).all (fun n => n < 100) := by native_decide

#print axioms t_dec   -- 't_dec' does not depend on any axioms
#print axioms t_nat   -- 't_nat' depends on axioms: [t_nat._native.native_decide.ax_1_1]
```

对比最后两行。`decide` 的结果内核重新算过一遍，干干净净零公理；`native_decide` 则在公理清单里留下一条自动生成的"信任标记"——它的意思是"这一步我们没让内核复核，直接相信了编译器跑出来的 `true`"。Lean 官方手册对此说得很坦白：这把*整个 Lean 编译器*加进了你的信任基础（trusted base）。早年的实现里这条信任叫 `Lean.ofReduceBool`，4.32.2 里换成了上面这种按声明生成的公理，概念没变：速度是真的，信任成本也是真的。自己写程序验证脚本时放心用；给定理证明库投稿时，审稿人会盯着它。

至于名字里的 `decide!`：它是社区扩展库 Batteries 提供的更激进变体，本书环境没有安装 Batteries，这里只混个脸熟。核心库里对应的旋钮是 `decide +kernel`（交给内核求值）和 `decide +native`（等价于 `native_decide`）。记住一句话就够：*能算的就别证，算不动的才轮到你。*

# 13.2 领域自动化
%%%
tag := "vol2-ch13-s4"
%%%



## 13.2.1 omega：线性整数算术的终结者
%%%
tag := "vol2-ch13-s5"
%%%



证明里最常见的尾活不是等式，是不等式：`n < m` 所以 `n + 1 ≤ m`，区间下标 `lo ≤ mid < hi`，循环边界 `i < size`……这些目标用 `rw` 没有等式可换，用 `simp` 它不认识，手工写得翻一堆 `Nat.le_of_lt` 之类的引理。`omega` 就是为这一整片领地生的：

```lean
example (n m : Nat) (h : n < m) : n + 1 ≤ m := by omega

example (a b : Int) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by omega

example (x y : Nat) : x + 3 + y ≤ x + 7 → y ≤ 4 := by omega
```

`omega` 是 Presburger 算术的判定过程——"带加法、比较、常数乘除的一阶整数逻辑是可判定的"，这是 1929 年就有的数学结论，而 `omega` 把这个判定过程做成了策略，从 Lean 4.6 起内置在核心库，零 import、零配置。`Nat` 和 `Int` 上的线性等式、不等式，以及它们的任意布尔组合（与、或、非、蕴含），它通吃。上下文里的线性假设（比如上面的 `h`、`h1`、`h2`）自动纳入推理。

最值得一提的是它对 *`Nat` 截断减法*的处理。回忆第 3 章那个坑：自然数没有负数，`1 - 2` 在 `Nat` 里截断到 `0`（第 3 章叫它饱和减法），而不是 `-1`。这个"截断"行为让无数手工算术证明翻车，但 `omega` 把截断语义建模得明明白白：

```lean
example (a b : Nat) : a - b ≤ a := by omega                    -- 截断也不会变大
example (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega    -- 不截断时减了能加回来
example (n : Nat) : (n - 3) + 3 ≥ n := by omega                -- 截断只会"少减"
```

`min`、`max`、对字面量的除法与取模，它同样认识：

```lean
example (n m : Nat) : min n m + max n m = n + m := by omega
example (n : Nat) : 2 * (n / 2) + n % 2 = n := by omega
```

比喻时间：`omega` 像一个只懂加减和比较的会计。加减乘除里，它只认"乘常数"这一列（`2 * n` 可以，`n * m` 不行），除法只认"除以常数"，但在这个账本的每一页上，它从不出错、从不喊累。比喻失效的地方账本上写得很清楚——把变量乘法递给它：

```
example (a b : Nat) : a * b = b * a := by omega
-- 错误：omega could not prove the goal:
-- a possible counterexample may satisfy the constraints
--   d ≥ 0
--   c ≥ 0
--   c - d ≥ 1
-- where
--  c := ↑b * ↑a
--  d := ↑a * ↑b
```

它把 `a * b` 和 `b * a` 当成两个互不相干的黑箱原子（报错里起名叫 `c` 和 `d`），然后诚实地告诉你："在我的线性世界里这题证不了，这是可能的反例形状。"读这条报错的方法：看到 `c := ↑b * ↑a` 这种"原子 = 非线性表达式"的映射，就知道是超纲了，而不是定理错了。这个定理是真的，但要靠归纳或 Mathlib 的 `ring`，不归 `omega` 管。

日常分工从此清晰：*算式化简找 `simp`，线性算术找 `omega`，具体有限命题找 `decide`。* 三个工人都不接的活——非线性、需要归纳、需要构造——才是你的活。

## 13.2.2 ring / linarith / `norm_num` / aesop：外援地图
%%%
tag := "vol2-ch13-s6"
%%%



上面说到"Mathlib 的 `ring`"——是时候摊开地图了。还有一批更强的自动化策略，它们不住在核心库，而是住在社区数学库 Mathlib 里。本章的 Lean 环境没有装 Mathlib（装库是第 18 章的正事），所以下面的代码只给看、不给本地编译，每段都标了"需在 Mathlib 项目中运行"。先认脸，以后读社区代码时它们满街都是。

- *`ring`*：交换（半）环中恒等式的终结者。凡是由交换律、结合律、分配律推出的等式——也就是你在草稿纸上"展开合并同类项"的那类代数体操——它一键完成。第 12 章练习里那五步 `rw` 的代数搬运，就是它一口吞的那种活。

- *`linarith`*：`omega` 的广义版。任意有序域（包括实数 `ℝ`）上的线性算术，能自动组合上下文里的假设做加权相加。

- *`norm_num`*：数值目标的化简器，擅长含大数字、幂、分母的具体计算。

- *`aesop`*：通用证明搜索。给它一个目标，它按规则集做目标导向的搜索，自己尝试分情形、引假设、套引理；`aesop?` 还能把搜到的证明打印成可粘贴的脚本。定位是"比 `simp` 更主动、比手写更省事"的中等强度自动化。

```
-- 需在 Mathlib 项目中运行（import Mathlib），本章不本地编译
import Mathlib

-- ring：代数恒等式一键
example (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

-- linarith：实数上的线性推理，omega 管不着 ℝ
example (x y : ℝ) (h1 : x + y ≤ 10) (h2 : y ≤ 3) : x + 2 * y ≤ 13 := by linarith

-- norm_num：数值计算收尾
example : (2 : ℝ) ^ 10 = 1024 := by norm_num

-- aesop：通用搜索，逻辑拼装题直接搜出证明
example (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by aesop
```

为什么是"先混脸熟"而不是立刻装上？两个原因。一是这些策略的正确性心智模型和本章三件套完全一样——各有领地、各有报错语言，先在小池塘里学会读"可能的反例"和 `made no progress`，换大船不晕；二是 Mathlib 的引入涉及项目结构、依赖缓存这些工程问题，值得单独一章（第 18 章）郑重对待，那时还会教你用定理搜索引擎找现成的引理，而不是每次都自己证。

# 动手试试
%%%
tag := "vol2-ch13-s7"
%%%



*练习 1（模仿）：各找各的工人。* 下面三个目标（前两个是第 12 章的老熟人），分别用最合适的一个策略一行关掉，并说出理由（为什么这个策略、而不是另外两个）：(a) `example (n : Nat) : n + 0 = n`；(b) `example (a b c : Nat) : (a + b) + c = a + (b + c)`；(c) `example (n : Nat) : n - 0 = n`。提示：有一个目标三个策略里有俩都能关掉，想想是哪个、为什么。

*练习 2（创造）：养一条自己的 simp 引理。* 定义 `triple (n : Nat) : Nat := n + n + n`，为它写一条 `@[simp]` 展开引理，然后让 `simp` 自动证明 `triple (triple 1) = 9`。提示：照抄 13.1.1 里 `myDouble` 的配方。

*练习 3（decide 家族）：* (a) 用 `decide` 证明 `(List.range 20).all (· < 20)`；(b) 把上限从 20 换成 5000，`decide` 还扛得住吗？换 `native_decide` 再试，并用 `#print axioms` 对比两者的公理清单。

*练习 4（破坏式）：读两条报错。* (a) 编译 `example (n : Nat) : n + 0 = n := by decide`，解释报错里 "free variables" 指什么、为什么 `decide` 对此无能为力。(b) 编译 `example (a b : Nat) : a * b = b * a := by omega`，在报错中找到 "a possible counterexample" 字样，说出 `where` 下面那两行赋值的含义，以及这个定理明明为真、`omega` 却放弃的原因。

*练习 5（simp at）：* 证明 `example (a b : Nat) (h : a * 1 = b + 0) : a = b`，要求不动目标、只化简假设。更进一步：试试把 `simp at h; exact h` 换成一个策略直接关门（提示：名字里带 `all`）。

## 参考解答
%%%
tag := "vol2-ch13-s8"
%%%



*练习 1：* (a) `by simp`——`n + 0 = n` 就是抽屉里的标配卡片 `Nat.add_zero`，化简即证明。(b) `by omega`——加法结合律是纯线性等式，在会计的账本上；`simp [Nat.add_assoc]` 也能混过去，但方向是侥幸。(c) `by simp` 或 `by omega` 都行：`Nat.sub_zero` 是 simp 卡片，而截断减法也在 `omega` 的建模范围内。这是三个练习里唯一"两个工人都接"的活。

*练习 2：*

```lean
def triple (n : Nat) : Nat := n + n + n

@[simp] theorem triple_eq (n : Nat) : triple n = n + n + n := rfl

example : triple (triple 1) = 9 := by simp
-- 展开两次 triple，剩下的 3+3+3 是具体数字，simp 顺带算掉
```

*练习 3：* (a) `by decide` 通过。(b) 5000 时 `decide` 撞递归深度上限（报错 `maximum recursion depth has been reached`），`native_decide` 秒过；`#print axioms` 显示前者零公理，后者带一条自动生成的 `..._native.native_decide.ax_...` 信任公理。

*练习 4：* (a) 报错 `Expected type must not contain free variables`。`n` 是上下文里的自由变量，代表"任意自然数"——判定程序只能算出具体命题的真假，没法穷举无穷多个 `n`，所以 `decide` 拒绝接单；这种"对任意"的命题属于推理的领地。(b) 报错里 `where` 下面写着 `c := ↑b * ↑a`、`d := ↑a * ↑b`：`omega` 把两个乘积整体当作互不相干的原子变量 `c`、`d` 来推理，在它的线性世界里 `c = d` 当然没有依据。定理为真需要乘法的交换律——超出线性算术的纲，要么归纳，要么（装了 Mathlib 之后）`ring`。

*练习 5：*

```lean
example (a b : Nat) (h : a * 1 = b + 0) : a = b := by
  simp at h    -- h 被化简成 a = b
  exact h

example (a b : Nat) (h : a * 1 = b + 0) : a = b := by
  simp_all     -- 假设和目标一起化简，发现 h 就是目标，直接关门
```

# 本章小结
%%%
tag := "vol2-ch13-s9"
%%%



- `simp` 是规则驱动的化简机：抽屉里是全部 `@[simp]` 引理，方向永远左到右、从复杂到简单；`simp [foo]` 临时加料，`simp at h` 化简假设，`simp only` 锁定依赖，`simp?` 让它自报卡片清单。
- `simp` 不构造、不管交换律、不适合做大证明的裸收尾；但它能关掉的证明，不要硬拆成 `rw`。
- `decide` 把可判定命题直接算出来：具体的、有限的命题归它，自由变量和假命题各有各的报错语言；`native_decide` 用编译器换速度，代价是公理清单里多一条对编译器的信任。
- `omega` 是 `Nat`/`Int` 线性算术的判定过程，核心库内置，连 `Nat` 截断减法、`min`/`max`、常数除法取模都能处理；变量乘法超纲时它会给出可能的反例。
- `ring`、`linarith`、`norm_num`、`aesop` 住在 Mathlib，本章只认脸；第 18 章正式安家。

# 下一站
%%%
tag := "vol2-ch13-s10"
%%%



工具备齐了：手动的 `rw`/`calc`/`induction`，自动的三件套，外加一张外援地图。下一章进入第三卷，我们把这些全部押上赌桌——验证真正的程序：先从一个直击灵魂的问题开始，"测试和证明，到底差在哪？"想跳读的读者：如果你对自动化本身已无兴趣，第 14 章的哲学讨论可以独立阅读；但第 15、16 章的程序验证会密集调用本章的三件套，值得回来补。

```lean
end ChVol2Ch13
```
