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

#doc (Manual) "第15章 实战一：列表操作与算术的验证" =>

%%%
tag := "ch-15"
file := "ch-15"
%%%

```lean
namespace ChVol3Ch15
```

> *本章地图*
>
> - *前置*：第 14 章（验证工作流）。如果你跳过了它，只需要知道：在 Lean 里验证一个函数分三步——用 `def` 写程序，用 `theorem` 把性质陈述成类型，再用 `by` 打开策略块，靠 `induction`、`simp`、`rw` 三板斧把目标收尾。
> - *你将学到*：亲手完成第一个"卡住—找引理—证完"的完整循环；提炼出一套可带走的列表引理证法模板；以慢幂为规范，验证一个分治版快速幂，并处理它的终止性。
> - *预计阅读时间*：约 35 分钟。

上一章我们把验证的流程走了一遍，但例子都太乖了——归纳上去，`simp` 一拍，完事。真实的证明很少这么顺利。这一章我们挑两个每个程序员都写过的函数——列表反转和快速幂——把它们证到底。你会体验到验证工作中最有代表性的两个时刻：*归纳假设不够用时怎么办*，以及*优化过的实现如何向朴素规范对齐*。

# 15.1 列表反转的完整验证
%%%
tag := "vol3-ch15-s1"
%%%



## 15.1.1 rev (rev xs) = xs：一个"显然"的定理为什么证不动
%%%
tag := "vol3-ch15-s2"
%%%



反转一个列表两次，得到原列表。这件事"显然"到没有人会写测试——但请你现在就试着证明它。你会发现，"显然"和"证得出"之间隔着一条相当具体的鸿沟。

先写实现。我们故意不用标准库的 `List.reverse`（它是尾递归加累加器的版本，证明起来要绕路），而是自定义一个最朴素的 `rev`，让归纳证明的结构和代码结构完全对齐：

```lean
def rev : List α → List α
  | [] => []
  | x :: xs => rev xs ++ [x]

#eval rev [1, 2, 3, 4]    -- [4, 3, 2, 1]
#eval rev ([] : List Nat) -- []
```

回忆一下函数式编程里的直觉：`++` 是列表拼接，`rev` 把首元素揪下来，把剩下的反转后拼到它前面。好，现在直接归纳：

```
theorem rev_involutive_naive (xs : List α) : rev (rev xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [rev]
    -- Infoview 此刻的目标：
    -- ⊢ rev (rev xs ++ [x]) = x :: xs
    sorry
```

`nil` 分支秒掉。`cons` 分支里，`simp [rev]` 把 `rev (x :: xs)` 按定义展开成 `rev xs ++ [x]`，然后……卡住了。盯着这个目标看：

```
⊢ rev (rev xs ++ [x]) = x :: xs
```

手里的归纳假设 `ih` 说的是 `rev (rev xs) = xs`，可目标里 `rev` 套着的不是 `rev xs`，而是 `rev xs ++ [x]`——假设根本对不上号。这就是列表证明里最经典的一堵墙：*归纳假设只覆盖"形状完全相同"的子问题，而目标里的子问题长得不一样*。

注意这个文件能编译，但 Lean 会给出 `declaration uses 'sorry'` 警告。`sorry` 是显式的留洞标记，编译器记着账——没还清的洞，不算证完。

那怎么办？回头看卡住的那个表达式 `rev (rev xs ++ [x])`：如果 `rev` 遇到 `++` 能"拆开"，事情就有戏。`rev (a ++ b)` 应该等于什么？把 `a ++ b` 整体倒过来，等于"先把 b 倒过来，再把 a 倒过来，接在一起"——注意顺序翻了：`rev (a ++ b) = rev b ++ rev a`。这就是我们缺的那块引理。先把它独立证出来：

```lean
theorem rev_append (xs ys : List α) :
    rev (xs ++ ys) = rev ys ++ rev xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, ih, List.append_assoc]
```

值得把每一步拆开看。`nil` 分支的目标是 `rev ([] ++ ys) = rev ys ++ rev []`，`simp [rev]` 用 `rev` 的定义和"`[]` 是 `++` 的单位元"把它磨平。`cons` 分支的目标是：

```
⊢ rev (x :: xs ++ ys) = rev ys ++ rev (x :: xs)
```

`simp [rev, ih]` 先把两边按定义展开、再用归纳假设改写 `rev (xs ++ ys)`，剩下 `(rev ys ++ rev xs) ++ [x] = rev ys ++ (rev xs ++ [x])`——纯粹是拼接的结合律，交给 `List.append_assoc` 收尾。（顺带一提，`List.append_assoc` 本身就是核心库登记的 `simp` 引理，不写它 `simp` 也常常自己能关上；写出来是为了让你看清"最后一步靠的是结合律"。）

引理到手，主定理就是三行：

```lean
theorem rev_involutive (xs : List α) : rev (rev xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rev, rev_append, ih]
```

`cons` 分支里，`simp [rev]` 再次把目标化到 `rev (rev xs ++ [x]) = x :: xs`，但这一回 `rev_append` 把它改写成 `rev [x] ++ rev (rev xs)`，即 `[x] ++ xs`，即 `x :: xs`——收工。

这个"卡住—提炼引理—再证"的循环不是失败后的补救，它就是验证工作的日常形态。卡住的目标本身就是引理的藏宝图：目标里哪个表达式让你没法用假设，就把关于它的分配律、交换律、结合律单独拎出来证。

## 15.1.2 列表引理套餐：一套能带走的证法模板
%%%
tag := "vol3-ch15-s3"
%%%



`rev_append` 不是孤例。列表函数的性质证明几乎都是同一个模子刻出来的。再看两个：

```lean
theorem length_append (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_comm, Nat.add_assoc]

theorem map_map (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map f).map g = xs.map (g ∘ f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
```

对比这两个证明和 `rev_append`、`rev_involutive`，骨架一模一样：

1. *对列表做归纳*——而且是对"被递归消费的那个列表"归纳（`xs` 而不是 `ys`），这样 `cons` 分支里函数定义才能展开一步、归纳假设才能正好接上；
2. *`nil` 分支*通常一句 `rfl` 或 `simp` 解决，因为定义在空列表上直接出值；
3. *`cons` 分支*把三样东西喂给 `simp`：函数自身的定义（自定义函数写 `simp [rev]`，库函数的定义它多半已认识）、归纳假设 `ih`、以及收尾用的算术/代数引理（结合律、交换律、分配律）；
4. 如果 `simp` 之后还剩一个纯算术的等式，`omega` 或一条 `Nat.*` 引理补刀。

这个模板在官方教程里被反复使用（*Functional Programming in Lean* 的 "Proving Equivalence" 一节就是用它证明尾递归反转等价于朴素反转）。也不必为"抄模板"心虚：核心库里的 `List.length_append`、`List.map_map` 等引理当年就是这么证出来的，我们重写一遍既是训练，也让你知道库里的弹药长什么样。以后在真实项目里，这些引理直接 `#check List.length_append` 拿来用即可。

也要交代这个模板在哪里失效，免得你第一次碰壁时怀疑人生。两种最常见的翻车：一是*归纳变量选错*——对 `ys` 归纳时函数定义一步都展不开，`simp` 无从下手，这时换回对"被递归消费"的那个参数归纳；二是*归纳假设不够一般*——比如尾递归函数带着累加器 `acc`，对固定 `acc` 归纳出的假设套不进递归调用，得把定理陈述改成对任意 `acc` 成立（`∀ acc, ...`）再归纳。后者就是 `rev_append` 教过我们的那招的升级版：卡住的目标永远在提示你"把什么一般化"。

# 15.2 算术性质验证：给快速幂上"双保险"
%%%
tag := "vol3-ch15-s4"
%%%



## 15.2.1 fastPow：以慢幂为规范证明等价
%%%
tag := "vol3-ch15-s5"
%%%



换一类问题。假设你在写一个密码学库的幂运算，朴素版本是这样：

```lean
def pow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * pow b n

#eval pow 2 10   -- 1024
```

`pow b n` 做 n 次乘法。太慢，于是你祭出分治：指数是偶数就先算一半再平方，是奇数就剥一层：

```lean
def fastPow (b n : Nat) : Nat :=
  if _h0 : n = 0 then
    1
  else if _h2 : n % 2 = 0 then
    let half := fastPow b (n / 2)
    half * half
  else
    b * fastPow b (n - 1)
termination_by n
decreasing_by
  · simp_wf
    exact Nat.div_lt_self (Nat.pos_of_ne_zero _h0) (by decide)
  · simp_wf
    omega

#eval fastPow 2 10  -- 1024
#eval fastPow 3 7   -- 2187
```

这次多了两行陌生的东西，先把它们读明白。这个函数不是结构递归——递归参数 `n / 2`、`n - 1` 都不是 `n` 的"直接子结构"，编译器没法从数据结构上看出它在缩小。`termination_by n` 是我们给出的*度量*：每次递归调用，`n` 这个自然数严格变小，而自然数不能无限严格下降，所以必然终止。`decreasing_by` 则是"请证明度量真的下降"的两笔账：第一笔 `n / 2 < n`（需要 `n ≠ 0`，这正是给 `if` 的条件起名 `_h0` 的用意，`Nat.div_lt_self` 一步到位）；第二笔 `n - 1 < n`，线性算术，`omega` 直接判掉。

这里要对你诚实：在 Lean 4.32 上，把这两行删掉其实也能编译——默认的终止性推断已经聪明到能自己猜出 `termination_by n` 并还清这两笔账。那我们为什么还写？两个理由。其一，默认推断像自动泊车：多数场合好使，但遇到更刁钻的递归（比如参数在嵌套函数调用里缩小）随时会失灵，失灵时你必须亲手补上这两行，所以机制得现在学。其二，显式写出度量是最好的文档——读者一眼就知道这个函数靠什么终止。

你可以把终止性检查理解成海关：Lean 要求每个递归函数出示"我不会死循环"的证明才放行，朴素递归出示的是结构本身，花哨递归就得出示度量加证词。海关绝不讲情面：把奇数分支改成 `b * fastPow b n`（递归参数不再缩小），即使保留 `termination_by n`，Lean 也会拒收，报错 `failed to prove termination`，后面还贴心地列出三条出路，包括 `Use 'decreasing_by' to specify your own tactic`。学会读这段报错，比背语法有用——动手试试一节就安排你亲手制造一次。

函数编过了，跑几个数也对：

```lean
#eval fastPow 3 7   -- 2187
#eval pow 3 7       -- 2187
```

但"跑几个数都对"正是我们上一章批判过的测试思维。奇偶分治这种写法，错一格（比如偶数分支写成 `half * b`）就能在某些指数上悄悄出错而另一些指数上碰巧正确。我们要的是全称保证：对*所有* `b` 和 `n`，`fastPow b n = pow b n`。慢幂在这里扮演*规范*（specification）的角色——它慢，但简单到不可能错；快幂是优化实现。验证的目标是让优化版向规范看齐，这是程序验证里最实用的套路之一，标准库和工业项目里遍地都是。

先备一块算术引理：指数相加等于幂相乘。

```lean
theorem pow_add (b m n : Nat) : pow b (m + n) = pow b m * pow b n := by
  induction n with
  | zero => simp [pow]
  | succ k ih =>
    have h : m + (k + 1) = (m + k) + 1 := by omega
    rw [h, pow, ih, pow, Nat.mul_left_comm]
```

`succ` 分支的手法和 15.1 同款：把指数整形到 `pow` 能展开一步的形状（`omega` 负责整形），展开、用归纳假设、再用乘法的左交换律把因子排成右边的顺序。

主定理需要比普通归纳更强的东西：`fastPow` 的递归调用在 `n / 2` 上，而 `n / 2` 不是 `n - 1`，对 `n` 做普通归纳拿到的假设用不上。我们用*强归纳*（假设对所有更小的 `m < n` 都成立），核心库里它叫 `Nat.strongRecOn`：

```lean
theorem fastPow_eq_pow (b n : Nat) : fastPow b n = pow b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold fastPow
    by_cases h0 : n = 0
    · subst h0; rfl
    · rw [dif_neg h0]
      by_cases h2 : n % 2 = 0
      · rw [dif_pos h2]
        dsimp only
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        rw [ih (n / 2) hlt]
        have h : n = n / 2 + n / 2 := by omega
        conv =>
          rhs
          rw [h, pow_add]
      · rw [dif_neg h2]
        have hlt : n - 1 < n := by omega
        rw [ih (n - 1) hlt]
        have h : n = (n - 1) + 1 := by omega
        conv =>
          rhs
          rw [h]
          simp only [pow]
```

这段证明比我们之前的都长，但它的结构*就是代码的结构*——这正是"证明跟着代码走"的范例。逐层看：

- `unfold fastPow` 把函数体展开，目标变成一个和源代码长得一样的嵌套 `if`；
- 定义里的 `if _h0 : n = 0` 是带假设的条件表达式（`dite`），所以分情形用 `by_cases`，改写用 `dif_neg`/`dif_pos`（普通 `if` 才用 `if_neg`/`if_pos`）。第一次看 `dif_neg` 会愣一下，正常——记住"`if h :` 命名的条件用 d 开头的版本"就够了；
- 偶数分支：`dsimp only` 把 `let half := ...` 就地展开，`rw [ih (n / 2) hlt]` 把两处 `fastPow b (n / 2)` 同时换成 `pow b (n / 2)`（`rw` 默认改写所有出现处）。剩下 `pow b (n/2) * pow b (n/2) = pow b n`：`omega` 给出 `n = n/2 + n/2`，`conv => rhs` 把注意力聚焦到等号右边（免得 `rw` 把左边的 `n` 也一起换掉），套 `pow_add` 收工；
- 奇数分支同理：`ih` 换掉 `fastPow b (n - 1)` 后，右边整形为 `pow b ((n-1) + 1)`，按 `pow` 的定义展开一步即与左边相同。

证完这一刻，你手里的东西比一千个测试用例都硬：`fastPow` 对所有输入等价于 `pow`。而且注意，整个证明没有引入任何对 `fastPow` 实现细节的"信任"——它依赖的只是展开定义、归纳假设和几块算术引理，全部由内核逐项检查。

反过来，证明还是一台 bug 探测器。不信把偶数分支改成有 bug 的 `half * b`，再跑同一个证明脚本：前面全都顺，唯独 `pow_add` 那步怎么都合不上——因为 `pow b (n/2) * b` 和 `pow b n` 之间根本不存在那条等式。*证明卡住的地方，往往就是实现出错的地方*；测试只能告诉你"某处有 bug"，证明尝试会把你领到 bug 所在的那个分支。这也是为什么验证社区常说：认真写一次证明，胜过随手写一百个测试。

# 动手试试
%%%
tag := "vol3-ch15-s6"
%%%



以下练习都在同一文件里完成，先导条件是本章的 `rev`、`length_append`、`pow` 定义。只用核心库。

*练习 1（模仿）*：证明 `map` 不改变列表长度：

```
theorem map_length (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length
```

提示：严格套 15.1.2 的模板，两行就够。

*练习 2（模仿）*：证明数列每一项乘 `k` 再求和，等于先求和再乘 `k`：

```
theorem sum_map_mul (k : Nat) (xs : List Nat) :
    (xs.map (fun x => k * x)).sum = k * xs.sum
```

提示：`cons` 分支需要 `List.sum_cons`（把 `(x :: xs).sum` 拆成 `x + xs.sum`）和乘法对加法的分配律 `Nat.mul_add`。

*练习 3（综合）*：证明 `rev` 不改变长度，即 `(rev xs).length = xs.length`。这一次 `simp` 不会全自动帮你到底——`rev` 是我们自己定义的，`cons` 分支需要你亲手用 `length_append` 把 `(rev xs ++ [x]).length` 拆开。提示：`simp only [rev]` 先展开定义，再 `rw`。

*练习 4（破坏式）*：把 15.2 的 `fastPow` 抄下来，做两步破坏并分别编译读报错。(a) 保留 `termination_by n`，把奇数分支改成 `b * fastPow b n`——这次报错是什么？和正文引用的三条出路对照一下。(b) 在 (a) 的基础上再把 `termination_by`/`decreasing_by` 两行删掉——报错变成了什么样？最后回答：这个坏函数如果 Lean 放行，`fastPow 2 3` 求值时会发生什么？（先别急着试，想清楚再 `#eval`，后果自负。）

## 参考解答
%%%
tag := "vol3-ch15-s7"
%%%



```lean
-- 练习 1
theorem map_length_v1 (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

-- 练习 2
theorem sum_map_mul_v2 (k : Nat) (xs : List Nat) :
    (xs.map (fun x => k * x)).sum = k * xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.sum_cons, ih, Nat.mul_add]

-- 练习 3
theorem rev_length (xs : List α) : (rev xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rev]        -- 展开定义：(rev xs ++ [x]).length = (x :: xs).length
    rw [length_append, ih] -- 拆开拼接、代入归纳假设
    simp                   -- [x].length 与 (x :: xs).length 的收尾
```

练习 3 有个诚实的备注：如果你直接写 `simp [rev, ih]`，大概率也能过——因为核心库自带的 `List.length_append` 已登记为 `simp` 引理，替你干了我们手动干的活。参考答案故意走手动路线，是为了让你看清每一步是谁在出力。

练习 4 的解读：(a) 保留了 `termination_by n`，所以 Lean 知道度量是 `n`，但递归调用 `fastPow b n` 处 `n` 没有变小，"度量下降"这笔账还不上，报 `failed to prove termination` 并给出三条出路。(b) 连度量声明也删了，Lean 先尝试结构递归，发现递归参数不是子结构，报 `failed to infer structural recursion`；接着默认推断也救不了它（`n` 到 `n` 没有任何下降可言），两段报错叠在一起。至于放行后果：`fastPow 2 3` 会展开成 `2 * fastPow 2 3`，即 `2 * (2 * (2 * ...))`，永不终止——所以第二步千万别真 `#eval`，它会挂着直到你打断求值。*终止性检查不是官僚主义，它是逻辑一致性的门卫*：一个可以定义 `bad : Nat` 且 `bad = bad + 1` 的系统里，什么命题都能"证明"。

# 本章小结
%%%
tag := "vol3-ch15-s8"
%%%



- 验证的完整循环是：归纳卡住 → 从卡住的目标里读出缺失的引理（如 `rev_append`）→ 先证引理再证主定理。
- 列表性质的通用模板：对被递归消费的列表做 `induction`；`nil` 用 `rfl`/`simp`；`cons` 用 `simp [定义, ih, 代数引理]`，必要时 `omega` 补刀。
- 非结构递归要用 `termination_by` 给出度量、`decreasing_by` 还清"度量下降"的账；终止性报错值得逐行读。
- "以朴素实现为规范，证优化实现等价"是程序验证的看家套路，`fastPow_eq_pow` 是其完整样板。
- 强归纳 `Nat.strongRecOn` 处理"递归在 `n/2` 上"的场景；证明结构可以贴着代码分支走（`by_cases` + `dif_pos`/`dif_neg`）。

# 下一站
%%%
tag := "vol3-ch15-s9"
%%%



下一章是本书第三卷的高潮：验证一个真正的排序算法。我们给插入排序立一份双条款的正确性合同——输出有序，且输出是输入的排列（不多一个元素，不少一个元素）。本章的引理循环和强归纳都会立刻派上用场。如果你对"把证明塞进类型"的风格更好奇，可以先翻第 17 章。

```lean
end ChVol3Ch15
```
