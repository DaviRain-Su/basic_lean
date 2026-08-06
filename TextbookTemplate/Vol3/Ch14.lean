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

#doc (Manual) "第14章 从程序到规范：验证的思维转身" =>

%%%
tag := "ch-14"
file := "ch-14"
%%%

```lean
namespace ChVol3Ch14
```

> *本章地图*
> - *前置章节*：第 9–13 章（命题即类型、策略、归纳与自动化）。如果你跳过了它们，只需要知道：`theorem` 陈述一个命题，`by` 后面跟一串策略，`omega` 能自动摆平线性整数算术目标。
> - *你将学到*：为什么"测试全过"不等于"程序正确"；怎样把口语里的"正确"翻译成可证明的数学命题（规范）；以及验证工程师的标准工作流——写程序、陈述性质、证明、提炼引理。
> - *预计阅读时间*：约 40 分钟（含练习）。

先讲一个事故。

假设你在写一个钱包应用的核心函数：从余额里扣掉一笔取款，返回新余额。用自然数写，三十秒搞定：

```lean
def withdraw (balance amount : Nat) : Nat := balance - amount
```

上线前你补了测试，连边界情况都想到了：

```lean
#eval withdraw 100 30    -- 70，普通取款 ✓
#eval withdraw 100 100   -- 0，恰好取光 ✓
#eval withdraw 0 0       -- 0，空账户 ✓
```

全绿。部署。三天后客服电话被打爆：有用户余额 100，取款 150，交易居然成功了——账户没有变成负数，而是安静地变成了 0，系统白白送出 150：

```
#eval withdraw 100 150   -- 0 ……交易居然"成功"了
```

罪魁祸首是第 3 章就埋下的伏笔：自然数的 `-` 是*截断减法*，`100 - 150` 在 `Nat` 里等于 0。类型系统没有骗你——`Nat → Nat → Nat` 说到做到，它确实返回了一个自然数。骗你的是你脑子里那句没说出口的话："取款金额当然不会超过余额。"这句话从来没有被写进任何能被机器检查的地方。

这个 bug 的恶劣之处不在于隐蔽，而在于*它通过了你会写出来的所有测试*。人写测试，挑的都是"合理"输入；而 bug 恰恰住在不合理的输入里。本章要做的事，就是把这个教训翻过来：从"跑几个例子看看对不对"，切换到"说清楚什么叫对，然后证明它"。欢迎来到第三卷——形式化验证。

# 14.1 什么是"程序正确"
%%%
tag := "vol3-ch14-s1"
%%%



## 14.1.1 测试只能证明 bug 存在
%%%
tag := "vol3-ch14-s2"
%%%



Dijkstra 有句被引用到起茧的话，大意是：测试可以展示 bug 的存在，却永远展示不了 bug 的不存在。用我们的故事说：三个 `#eval` 全绿，能推出 `withdraw` 正确吗？不能，它只说明这三个点碰巧没事。那对多少个点抽查才够？`balance × amount` 的组合有无穷多对——任何有限的测试集，在无穷面前覆盖率都是零。

定理和测试的差别，写在类型签名里就能看见：

```
-- 测试：三个数据点上的三次抽查
#eval max' 3 7   -- 7

-- 定理：一句话管辖所有 (a, b) 的组合，无穷多个
theorem max'_ge_left (a b : Nat) : max' a b ≥ a
```

`#eval` 是"我问了三个人"；以 `(a b : Nat)` 开头的全称命题是"我替所有人签了合同"。前者是采样，后者是普查——而且是真正完成的普查，因为证明项会被 Lean 内核逐条规则核对，不靠任何抽样运气。

Lean 还给了你一个测试框架给不了的体验：*失败会当场喊出来*。假如你想把那个有 bug 的行为供奉成定理：

```
theorem withdraw_always_ok : (withdraw 100 150) + 150 = 100 := by
  decide
-- Tactic `decide` proved that the proposition
--   withdraw 100 150 + 150 = 100
-- is false
```

编译器直接宣布命题为假。在纯测试的世界里，这个场景叫"上线后用户发现"；在这里，它在类型检查的半秒钟内被拦下。

公平起见，得提一句测试阵营的反击：以 QuickCheck 为代表的性质测试（property-based testing）不再逐个写用例，而是让你陈述"对随机生成的输入，某性质总成立"，由机器生成几百上千个随机数据点去撞。注意它让你写下的那个"性质"——"反转两次等于原列表""排序后长度不变"——恰恰就是规范的雏形。性质测试是测试与证明之间的中间地带：覆盖面远超手工用例，但仍然是采样，撞一万次没翻车不等于第一万零一次安全。Lean 的世界里你可以把同一条性质从随机抽查直接升级为定理，这是别的语言给不了的晋升通道。

但别把证明神化。证明能保证的是"程序满足规范"，保证不了"规范本身是你想要的"。如果规范写错——比如写成"余额永不为负"——那个有 bug 的 `withdraw` 照样能被证明"正确"。证明把 bug 从程序里赶出去，却可能把它赶进规范里。所以下一个问题才是真问题：怎么把"正确"说清楚？

## 14.1.2 规范：把"正确"翻译成数学命题的艺术
%%%
tag := "vol3-ch14-s3"
%%%



做个思想实验。客户说："给我写一个排序函数，要正确。"你觉得需求再清楚不过——直到你追问一句：什么叫正确？

"输出的列表从小到大排好。"好，这是候选规范一。现在看这个实现：

```lean
/-- 永远返回空表的"排序" -/
def cheatSort₁ (_xs : List Nat) : List Nat := []

#eval cheatSort₁ [3, 1, 2]   -- []
```

空列表当然"从小到大排好"——一个元素都没有，哪来的逆序对？`cheatSort₁` 完美满足规范一，同时完美地没用。你赶紧补一句："……而且不能把元素弄丢！"于是有了候选规范二："输出和输入包含同样一批元素。"再看这个：

```lean
/-- 原样返回的"排序" -/
def cheatSort₂ (xs : List Nat) : List Nat := xs

#eval cheatSort₂ [3, 1, 2]   -- [3, 1, 2]
```

元素一个不多一个不少，可惜根本没排。两个骗子各自满足一半规范，合起来才拼出"正确"的全貌：*输出有序，且输出是输入的排列*。两条缺一不可。

把第一条翻译成 Lean，用第 4 章学过的归纳类型逐条穷举"什么样的列表算有序"：

```lean
inductive IsSorted : List Nat → Prop
  | nil : IsSorted []                 -- 空列表有序
  | single (x : Nat) : IsSorted [x]   -- 单元素列表有序
  | cons {x y : Nat} {ys : List Nat} :
      x ≤ y → IsSorted (y :: ys)      -- 头两个元素排对位置，
      → IsSorted (x :: y :: ys)       -- 且尾巴也有序
```

第二条"是同一批元素的重新排列"，标准库里已有现成的 `List.Perm`。于是第 16 章要签的总合同长这样：

```
-- 第 16 章的终点（规范示意；排序函数 isort 尚未定义，这段不用于编译，
-- 现在只需读懂它说了两件事）
theorem insertionSort_correct (xs : List Nat) :
    IsSorted (isort xs) ∧ List.Perm xs (isort xs)
```

这个思想实验的教训值得单独记住：*"说清楚要什么"经常比"做到"更难。* 口语里的"正确"是一团模糊的直觉，规范（specification）的工作就是把它拆开、摊开，写成可以被反驳的命题。写规范时最要警惕的正是 `cheatSort₁` 这种"技术上满足"的漏洞——需求文档里的每句话，都要经得起一个故意抬杠的实现来钻空子。

也要知道规范的边界在哪里。上面这份合同对排序*多快、用多少内存、稳不稳定*只字未提——一个慢得离谱但逐条履约的实现照样算"正确"。这不是疏忽，而是规范的本性：它只管辖你写进去的性质。所以验证工程师的成熟标志不是"证得多"，而是"知道哪些性质值得写成定理、哪些留给基准测试和 code review"。

# 14.2 验证工作流
%%%
tag := "vol3-ch14-s4"
%%%



## 14.2.1 程序 → 定理 → 证明 → 引理的循环
%%%
tag := "vol3-ch14-s5"
%%%



理论够了，走一遍完整流程。验证工程师的日常是这样一个循环：

1. *写程序*：像前两卷一样写 `def`，先让它能跑、能 `#eval`。
2. *陈述性质*：把"它应该满足什么"写成 `theorem`。从傻乎乎的小性质开始，别一上来就憋大招。
3. *证明*：进 `by` 块施工。卡住了只有两种原因——命题是假的（回第 2 步改规范，或回第 1 步改程序），或者缺一块垫脚石（进第 4 步）。
4. *提炼引理*：把卡住你的那个中间断言独立成一个 `theorem`，先证它，再回来用它。然后回到第 2 步，陈述下一个性质。

实验对象选一个简单到不可能写错的函数——取两个自然数的较大者。名字叫 `max'`，躲开标准库里已有的 `max`：

```lean
def max' (a b : Nat) : Nat := if a ≥ b then a else b

#eval max' 3 7   -- 7
#eval max' 7 3   -- 7
```

第 1 步完成，冒烟测试正常。第 2 步：陈述性质。问自己："我对 `max'` 的直觉是什么？"大概有三条：它不小于左边、它不小于右边、它的结果不是 a 就是 b。把三条直觉逐条翻译成命题，第一条：

```lean
theorem max'_ge_left_v1 (a b : Nat) : max' a b ≥ a := by
  unfold max'    -- 展开定义，目标露出里面的 if
  split          -- 把 if 劈成两个世界：a ≥ b 的世界和 ¬ a ≥ b 的世界
  <;> omega      -- 两个世界里，结论都是一眼看穿的算术
```

三行策略，每行都值得说。`unfold max'` 把函数定义摊开；`split` 是第 10 章 `cases` 的亲戚，专拆 `if` 和 `match`，把"条件成立"与"条件不成立"分成两个目标；`<;>` 表示"后面的策略对剩下的每个目标各来一遍"，于是 `omega` 两次出手，分别在一个揣着 `a ≥ b` 假设的世界和一个揣着 `¬ a ≥ b` 假设的世界里算完这笔账。

第二条性质是把 a 换成 b，证明脚本原样复用：

```lean
theorem max'_ge_right (a b : Nat) : max' a b ≥ b := by
  unfold max'
  split <;> omega    -- 第二个世界里，¬ a ≥ b 恰好就是 b > a
```

第三条最有趣：结果必然是输入之一。可以叫它"没有无中生有"——`max'` 不会偷偷造出第三个数：

```lean
theorem max'_eq_or (a b : Nat) : max' a b = a ∨ max' a b = b := by
  unfold max'
  split
  · left; rfl     -- 世界一：max' a b 就是 a
  · right; rfl    -- 世界二：max' a b 就是 b
```

`split` 之后，每个世界里的 `if` 都已选定分支，`max' a b` 按定义直接归约成 `a` 或 `b`，所以连 `omega` 都用不上，`rfl` 关门。

现在演示第 4 步的回报。想证 `max' a a = a`（自己和自己取最大，当然是自己），不必再拆一次 `if`——把现成的引理当积木拼：

```lean
theorem max'_self (a : Nat) : max' a a = a := by
  cases max'_eq_or a a with
  | inl h => exact h   -- max' a a = a 的情况
  | inr h => exact h   -- 还是 max' a a = a，只是从右边走来
```

三条引理各管一段：`ge_left` 和 `ge_right` 管大小，`eq_or` 管身份。以后每证一条定理，积木盒里就多一块；到第 15 章你会看到，列表验证能把这盒子积出十几块。这就是循环的全貌：程序不变，定理越攒越多，而每条定理都是内核检查过的、对所有输入成立的合同。

顺带体会一个工程上的红利：定理是*永不腐烂的回归测试*。哪天你把 `max'` 的实现改成 `(a + b + (a - b)) / 2` 之类的花哨版本，只要性质还成立，证明顶多重跑一遍；一旦改错了——比如把 `≥` 手滑敲成 `>`——重新编译时 `omega` 立刻报错，精确指到出事的那条性质。测试套件会随代码腐化、被注释、被遗忘；定理和程序住在同一个文件里，由同一个编译器盯着，想分手都分不掉。

最后回到开场的事故，给它开个药方。`withdraw` 的病根是前提"amount ≤ balance"无处可写——写成定理的前提就行：

```lean
theorem withdraw_spec (balance amount : Nat) (h : amount ≤ balance) :
    (balance - amount) + amount = balance :=
  Nat.sub_add_cancel h   -- 标准库现成引理；换成 by omega 也能秒证
```

读法："只要金额不超过余额，扣完再补回去必然账平。"前提 `h` 像合同里的条款，不满足条件的调用根本不在这份合同的管辖范围内——当初测试漏掉的那片区域，如今被白纸黑字圈了出来。

## 14.2.2 动手试试：为 max' 家族添丁
%%%
tag := "vol3-ch14-s6"
%%%



1. *（模仿）* 定义 `min' (a b : Nat) : Nat := if a ≤ b then a else b`，仿照本节证明三条定理：`min'_le_left : min' a b ≤ a`、`min'_le_right : min' a b ≤ b`、`min'_eq_or : min' a b = a ∨ min' a b = b`。提示：三条证明脚本和 `max'` 版本逐字同构。
2. *（破坏式）* 把 `max'_ge_left` 的结论偷偷加强成 `max' a b ≥ a + 1`，原样执行 `unfold max'`、`split <;> omega`。你会收到报错 `omega could not prove the goal: a possible counterexample may satisfy the constraints ...`。解读它：`omega` 不光说"证不出来"，还提示"可能存在反例"。请手工找一组具体的 `a`、`b` 让命题失败（试试最小的那两个数），用 `#eval` 验证你的反例。教训：`omega` 的反例提示是区分"命题是假的"和"我技巧不够"的第一信号——先找反例，再怀疑自己的策略水平。
3. *（翻译练习，只陈述不证明）* 把下面两句口语规范写成 `theorem` 陈述，证明处留 `sorry` 即可：
   - "列表反转两次等于原列表。"
   - "对任意列表，`length` 不会因为它被 `map` 过而改变。"
4. *（创造）* 给 `withdraw` 打另一种补丁：不改定理，改程序。定义 `withdraw? (balance amount : Nat) : Option Nat`，金额超过余额时返回 `none`，否则返回 `some` 新余额；再陈述并证明一条定理："只要它返回了 `some r`，账就是平的。"提示：对前提等式 `h` 做 `unfold ... at h` 和 `split at h`，`none = some r` 的那个世界用 `contradiction` 打发。做完想想：给定理加前提、给程序加防御，这两条路线你更喜欢哪条？为什么？

## 参考解答
%%%
tag := "vol3-ch14-s7"
%%%



```
-- 练习 1
def min' (a b : Nat) : Nat := if a ≤ b then a else b

theorem min'_le_left (a b : Nat) : min' a b ≤ a := by
  unfold min'; split <;> omega

theorem min'_le_right (a b : Nat) : min' a b ≤ b := by
  unfold min'; split <;> omega

theorem min'_eq_or (a b : Nat) : min' a b = a ∨ min' a b = b := by
  unfold min'; split
  · left; rfl
  · right; rfl

-- 练习 2：a = 0, b = 0 就是反例——max' 0 0 = 0，而 0 ≥ 0 + 1 不成立
-- #eval max' 0 0   -- 0

-- 练习 3（sorry 是显式"留洞"标记，编译器会警告，陈述本身已达标）
theorem rev_involutive (xs : List Nat) : xs.reverse.reverse = xs := sorry

theorem length_map (xs : List Nat) (f : Nat → Nat) :
    (xs.map f).length = xs.length := sorry

-- 练习 4
def withdraw? (balance amount : Nat) : Option Nat :=
  if amount ≤ balance then some (balance - amount) else none

theorem withdraw?_spec (balance amount r : Nat)
    (h : withdraw? balance amount = some r) :
    r + amount = balance := by
  unfold withdraw? at h
  split at h
  · have h' := Option.some.inj h   -- some 相等，内容相等
    omega
  · contradiction                  -- none = some r 的世界不存在
```

# 本章小结
%%%
tag := "vol3-ch14-s8"
%%%



- 测试是采样，定理是普查：再多 `#eval` 全绿也只覆盖有穷个点，`theorem` 一句话管辖所有输入。
- 证明只保证"程序满足规范"；规范写错，证明做得越漂亮越危险。
- "正确"往往要拆成好几条性质才说得清——排序就要"有序"和"是输入的排列"两条腿，缺一条就有骗子实现来钻空子。
- 验证工作流是个循环：写程序 → 陈述性质 → 证明 → 卡住就提炼引理，积木越攒越多。
- `unfold` 摊开定义、`split` 劈开 `if`、`omega` 收尾算术，是小型验证的三件套。

# 下一站
%%%
tag := "vol3-ch14-s9"
%%%



下一章进入实战：给列表反转证"两次反转回到原样"，给快速幂证"和慢速幂等价"，你会亲眼看到第 4 步"提炼引理"如何在真实证明里救场。再往后第 16 章兑现本章的欠条——把插入排序的两半合同都签了。如果你对"让 bug 根本无法表示"更好奇，也可以直接跳第 17 章看依赖类型。

```lean
end ChVol3Ch14
```
