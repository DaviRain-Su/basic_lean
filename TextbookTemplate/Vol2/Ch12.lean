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

#doc (Manual) "第12章 等式推理与数学归纳法" =>

%%%
tag := "ch-12"
file := "ch-12"
%%%

```lean
namespace ChVol2Ch12
```

> *本章地图*
> - *前置章节*：第 10、11 章（策略与逻辑积木）。如果你跳过了它们，只需要知道：`by` 进入策略模式，`intro` 把前提搬进上下文，`exact` 用一项证据精确关门，Infoview 里 `⊢` 右边是当前目标、左边是能用的假设。
> - *你将学到*：用 `rw` 做等式替换（顺着改、逆着改、在假设里改）；用 `calc` 写出教科书式的链条推导；用 `induction` 完成本书第一个真正的数学定理——加法交换律；以及理解"递归的形状就是证明的形状"。
> - *预计阅读时间*：约 50 分钟（含练习）。

先做一个实验。下面两个等式，看起来难度差不多：

```lean
example : 2 + 3 = 5 := rfl              -- 通过
example (n : Nat) : n + 0 = n := rfl    -- 也通过
```

但第三个就不客气了：

```
example (n m : Nat) : n + m = m + n := by rfl
-- Tactic `rfl` failed: The left-hand side
--   n + m
-- is not definitionally equal to the right-hand side
--   m + n
```

凭什么前两个"免费"，第三个就要收费？区别在于 `rfl` 只认*定义相等*：`2 + 3` 和 `5` 按定义展开后是同一样东西，`n + 0` 按 `Nat` 加法的定义也能一步归约成 `n`（内建加法是对第二个参数递归的，所以 `n + 0` 这一侧是"白送"的）。而 `n + m = m + n` 对任意变量成立，靠展开定义永远磨不平——它需要*推理*，而且是数学里最古老的那一种：归纳法。

这一章我们全程"手动挡"：每条重写、每步归纳都自己动手。下一章的自动挡（`simp`、`omega`）能秒掉本章几乎所有目标，但只有你亲手推过一遍，才会知道自动挡替你做了什么。

# 12.1 等式与重写
%%%
tag := "vol2-ch12-s1"
%%%



## 12.1.1 rw：顺着改、逆着改、在假设里改
%%%
tag := "vol2-ch12-s2"
%%%



数学家证明等式时从不写 `Eq.trans (Eq.trans ...) ...` 这种嵌套怪物，他们做的事用编辑器的话说叫*查找替换*：看到 `a = b`，就把式子里的 `a` 换成 `b`。`rw`（rewrite）就是把这个动作搬进了 Lean，只是它有个洁癖——只替换"已被证明相等"的东西。

顺着改（用等式的左边换右边）：

```lean
example (a b c : Nat) (h : a = b) : a + c = b + c := by
  rw [h]
  -- rw 找到目标中的 a，换成 b，目标变成 b + c = b + c，自动关闭
```

注意最后一行注释里说的"自动关闭"：`rw` 改完之后会顺手试一次 `rfl`，两边一样了就直接关门，不用你再写一句。所以大部分 `rw` 证明的末尾看不到 `rfl`。

逆着改（用右边换左边），写一个 `←`（输入 `\l`，或者直接打 `<-`）：

```lean
example (a b c : Nat) (h : a = b) : b + c = a + c := by
  rw [← h]
  -- ←h 的意思是：拿 h 的右边 b 当"查找词"，替换成左边 a
  -- 目标里的 b 被换成 a，变成 a + c = a + c，收工
```

方向的死规则只有一条：*`rw [h]` 把 `h` 左边的样子替换成右边；`rw [← h]` 把右边的样子替换成左边。* 查找词永远是箭头指向的那一侧。第一次写反方向是人之常情，编译器会立刻用"没找着查找词"的报错提醒你，改过来就是。

顺带说个陷阱：上面这个例子其实不写箭头也能混过去——`rw [h]` 会把目标里的 `a` 换成 `b`，得到 `b + c = b + c`，同样关门。`rw` 在等式两边都出现相关项时意外地宽容，但别靠运气写证明：选方向时想清楚"我要把哪一项磨成哪一项"。

第三种改法：默认 `rw` 只动目标，想改假设要加 `at`：

```lean
example (a b c d : Nat) (h1 : a = b) (h2 : a + c = d) : b + c = d := by
  rw [h1] at h2
  -- h2 现在是 b + c = d
  exact h2
```

为什么需要 `at`？因为目标 `b + c = d` 里根本没有 `a`，直接 `rw [h1]` 会吃到一条每个 Lean 用户都眼熟的报错：

```
-- Tactic `rewrite` failed: Did not find an occurrence of the pattern
--   a
-- in the target expression
--   b + c = d
```

这条报错的意思是"查找词没命中"，九成情况下要么方向反了（加 `←`），要么你想改的东西在假设里（加 `at h2`）。破坏式练习里我们还会跟它见面。

`rw` 的素材不只是手头上下文里的假设：任何已证的定理都是等式弹药，包括标准库里的，而且可以带上参数先实例化：

```lean
-- 库定理 Nat.mul_comm : a * b = b * a，先把 a、b 填好再替换
example (n : Nat) : 2 * (n + 1) = (n + 1) * 2 := by
  rw [Nat.mul_comm 2 (n + 1)]

-- 和 at 组合：把假设里的乘法分配开
example (a b c : Nat) (h : a * (b + c) = 5) : a * b + a * c = 5 := by
  rw [Nat.mul_add] at h
  exact h
```

不写参数直接 `rw [Nat.mul_comm]` 也行，`rw` 会拿目标里第一个能匹配的位置去填——但交换律这种"两边都能套"的引理，交给它猜经常猜错位置，显式给参数是更稳的习惯。

`rw` 这个"查找替换"的比喻在哪里失效？两处。第一，它不理解计算：目标 `2 + 3 = 5` 里没有哪个子项叫"待替换的东西"，`rw` 帮不上忙，那是 `rfl` 的地盘。第二，它看不懂藏在定义背后的东西——`rw` 收尾时那次顺手的 `rfl` 只认"一眼可见"的相等，不肯展开函数定义。这个细节马上会在加法交换律里咬我们一口。

## 12.1.2 calc：写出教科书式的链条推导
%%%
tag := "vol2-ch12-s3"
%%%



一步替换叫 `rw`，把一串替换连成推导链，纸上的写法是：

```
(x + y)² = (x + y)·x + (x + y)·y   （分配律）
         = x·x + y·x + (x + y)·y   （分配律）
         = …
```

`calc` 把这种"对齐的演算"原样搬进 Lean：每一步一行，`_` 表示"上一行的结果"，`:=` 后面是这一步的理由。

```lean
example (x y : Nat) : (x + y) * (x + y) = x * x + y * x + x * y + y * y :=
  calc (x + y) * (x + y)
    _ = (x + y) * x + (x + y) * y       := by rw [Nat.mul_add]
    _ = x * x + y * x + (x + y) * y     := by rw [Nat.add_mul]
    _ = x * x + y * x + (x * y + y * y) := by rw [Nat.add_mul]
    _ = x * x + y * x + x * y + y * y   := by rw [← Nat.add_assoc]
```

`Nat.mul_add` 是 `a * (b + c) = a * b + a * c`，`Nat.add_mul` 是另一方向的分配律，都是标准库里现成的引理。每一步就是一个小的 `by` 证明，想在哪一步停下来，就把光标放上去，Infoview 会告诉你这一步要证什么。这就是 `calc` 的价值：证明不再是挤成一团的项，而是可以逐行检查、逐行调试的推导稿。

`calc` 不止串等号。`=`、`≤`、`<` 这些关系都可以混排在同一条链里，Lean 会自动把相邻步骤"传递"起来：

```lean
example (a b c d : Nat) (h1 : a = b) (h2 : b ≤ c) (h3 : c + 1 < d) : a < d :=
  calc
    a = b     := h1
    _ < b + 1 := Nat.lt_succ_self b      -- b < b + 1
    _ ≤ c + 1 := Nat.succ_le_succ h2     -- 两边同加 1，≤ 保持
    _ < d     := h3
```

结论 `a < d` 是从"`=` 接 `<` 接 `≤` 接 `<`"里自动合成的。背后的机制是类型类（有一个 `Trans` 实例的关系才能进 `calc`），第 6 章的接口思想在这里又露了一次脸；平时你用不着关心它，链不起来时编译器会直说。

# 12.2 归纳法
%%%
tag := "vol2-ch12-s4"
%%%



## 12.2.1 induction：完整走一遍加法交换律
%%%
tag := "vol2-ch12-s5"
%%%



回到开场那个收费的等式。`n + m = m + n`，这是本书第一个*真正的数学定理*——前面十一章我们证的都是逻辑体操，从这里开始是数学。给它一点仪式感：为了让证明的每一步都"有话可讲"，我们把加法重新发明一遍。

```lean
namespace Ch12

/-- 我们自己发明的加法：对第一个参数做递归 -/
def add : Nat → Nat → Nat
  | Nat.zero, n => n                  -- 0 加 n 就是 n
  | Nat.succ m, n => Nat.succ (add m n)  -- (m+1) 加 n，等于先加再包一层 succ
```

（为什么要包一层 `namespace Ch12`？`add` 这个名字太容易和标准库撞车，自定义的类型与函数养成包命名空间的习惯。）

注意这个定义只对*第一个*参数分情形。这意味着 `add 0 n = n` 和 `add (m+1) n = (add m n) + 1` 是定义白送的，而镜像位置的两条——`add n 0 = n` 和 `add n (m+1) = (add n m) + 1`——不白送，得证。

怎么知道该证这两条？不是未卜先知，是被卡住之后反推出来的。不信你直接对 `add n m = add m n` 做归纳：`succ` 分支走到 `(add n m).succ = add m (n + 1)` 时，`add` 的定义只对第一个参数展开，右边的 `add m (n + 1)` 纹丝不动——你缺一条"`succ` 在第二个参数上也能提到外面"的引理，这就是 `add_succ`；`zero` 分支同理逼出 `add_zero`。引理不是从天上掉下来的，是卡住的目标开口要的。这是定理证明里最值得养成的直觉：*先证卡住你的那一步*。

第一块垫脚石，`add_zero`。策略是 `induction`：对 `n` 归纳。

```lean
theorem add_zero (n : Nat) : add n Nat.zero = n := by
  induction n with
  | zero =>
      -- 目标：add 0 Nat.zero = 0
      rfl                    -- 这条分支按定义就归约掉了
  | succ n ih =>
      -- n : Nat
      -- ih : add n Nat.zero = n   ← 归纳假设，白送的前提
      -- 目标：add (n + 1) Nat.zero = n + 1
      rw [add]
      -- 目标：(add n Nat.zero).succ = n + 1    （定义展开一步）
      rw [ih]
      -- 目标：n.succ = n + 1，两边一眼相等，rw 顺手关门
```

`induction n with` 把目标拆成两个：`zero` 分支证"第一块多米诺骨牌会倒"，`succ` 分支给你一个叫 `ih`（induction hypothesis，归纳假设）的前提——"第 n 块倒了"，要证"第 n+1 块也倒"。这里的 `ih` 就是整个归纳法的灵魂：它是白捡的前提，别的证明技术给不了你。

第二块垫脚石，`add_succ`，结构一模一样，只是要在目标两侧各展开一步定义：

```lean
theorem add_succ (n m : Nat) : add n (Nat.succ m) = Nat.succ (add n m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      -- 目标：add (n + 1) m.succ = (add (n + 1) m).succ
      rw [add]   -- 左边展开成 (add n m.succ).succ
      rw [ih]    -- 归纳假设把 add n m.succ 换成 (add n m).succ
      rw [add]   -- 右边也展开成 (add n m).succ，收工
```

主定理登场。加法交换律：

```lean
theorem add_comm (n m : Nat) : add n m = add m n := by
  induction n with
  | zero =>
      -- 目标：add 0 m = add m 0
      rw [add_zero]
      -- 目标变成 add 0 m = m
      -- 注意！rw 顺手试的 rfl 在这里失灵了：
      -- 它不肯展开 add 的定义，看不见 add 0 m 和 m 是一回事
      rw [add]
      -- 现在目标 m = m，关门
  | succ n ih =>
      -- n m : Nat
      -- ih : add n m = add m n
      -- 目标：add (n + 1) m = add m (n + 1)
      rw [add]
      -- 目标：(add n m).succ = add m (n + 1)
      rw [add_succ]
      -- 目标：(add n m).succ = (add m n).succ
      rw [ih]
      -- 目标：(add m n).succ = (add m n).succ，关门

end Ch12
```

逐行读 `succ` 分支：左边按定义展开一层，右边用垫脚石 `add_succ` 把 `succ` 提到最外面，于是两边都顶着一层 `.succ`，剩下的 `add n m = add m n` 恰好就是归纳假设。整个证明的形状像齿轮咬合：定义转一格，引理转一格，归纳假设收网。

最后验明正身——这个定理有没有偷偷用什么公理？

```lean
#print axioms Ch12.add_comm
-- 'Ch12.add_comm' does not depend on any axioms
```

零公理依赖。它只由 `Nat` 的构造子和归纳原理搭成，干干净净。

列表上的归纳是完全相同的手法。回忆第 5 章的列表：`[]` 和 `x :: xs` 两个构造子，于是 `induction` 给你 `nil` 和 `cons` 两个分支。证一条"拼接的长度等于长度相加"：

```lean
theorem length_append (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
      -- 目标：([] ++ ys).length = [].length + ys.length
      -- 按定义，左边就是 ys.length，右边是 0 + ys.length
      -- 内建加法对第二个参数递归，所以 0 + ys.length 不白送，
      -- 要用库里的 Nat.zero_add 把它翻过来
      exact (Nat.zero_add _).symm
  | cons x xs ih =>
      -- ih : (xs ++ ys).length = xs.length + ys.length
      -- show 把目标换成一个定义相等的写法，让 rw 看得见模式
      show (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
      rw [ih, Nat.add_right_comm]
```

`nil` 分支里有个容易踩的坑：为什么不写 `rw [Nat.zero_add]`？因为 `rw` 的"查找词"是字面上的 `0 + ?n`，而目标里写的是 `[].length + ys.length`——`[].length` 虽然按定义等于 `0`，`rw` 却不愿意替你展开定义去看穿它。`exact` 没有这种洁癖，它接受定义相等，所以一行搞定。`cons` 分支里的 `show` 则是反过来利用定义相等：把目标手工展开成 `rw` 友好的形状。几条策略的性格差异，这一道题里全演示了。

## 12.2.2 结构递归与归纳证明的对偶：递归的形状就是证明的形状
%%%
tag := "vol2-ch12-s6"
%%%



现在把 `add_zero` 的策略版证明和另一种写法并排摆出来：

```lean
namespace Ch12

-- 策略版（就是 12.2.1 里证过的那个，此处仅作对照，别重复定义）：
-- theorem add_zero (n : Nat) : add n Nat.zero = n := by
--   induction n with
--   | zero => rfl
--   | succ n ih => rw [add, ih]

-- 项版：直接写递归的证明项
theorem add_zero' : ∀ n : Nat, add n Nat.zero = n
  | Nat.zero => rfl
  | Nat.succ n => congrArg Nat.succ (add_zero' n)

end Ch12
```

盯十秒钟，你会看到第 5 章的幽灵。项版 `add_zero'` 就是一个普普通通的递归函数：对 `n` 模式匹配，`zero` 分支直接返回，`succ` 分支*递归调用自己*、再在结果外面包一层东西。区别只在"包"的是什么：写 `add` 时我们包的是 `Nat.succ`（把数据变大），写证明时包的是 `congrArg Nat.succ`（把"`add n 0 = n` 的证据"升级成"`(add n 0).succ = n.succ` 的证据"）。

这不是巧合，是同一件事的两个侧面：

:::table +header
*
  * 第 5 章写递归函数
  * 这一章写归纳证明
*
  * 沿构造子拆*数据*
  * 沿构造子拆*命题*
*
  * `zero` / `succ` 两个分支
  * `zero` / `succ` 两个子目标
*
  * 对更小的 `n` 递归调用
  * 对更小的 `n` 使用归纳假设 `ih`
*
  * 递归结果外包 `succ`
  * 归纳假设外包 `congrArg succ`
:::

`induction` tactic 做的事，就是帮你把那个递归的证明项自动搭出来——`ih` 就是递归调用的结果。顺便分清一对容易混淆的兄弟：`cases` 也按构造子拆目标，但它*不给*归纳假设，适合拆 `Or`、`And` 这类"没有递归结构"的证据；`induction` 多给的那句 `ih`，正是归纳类型上"递归"二字的含义。所以第 5 章学的终止性检查在这里依然值班：归纳假设只能用在"更小"的构造子上，正如递归调用必须朝着基本情况收敛。你永远拿不到关于 `n + 1` 的归纳假设去证 `n + 1` 的情形，那相当于函数调用自身却不收敛，Lean 一概拒绝。

"递归的形状就是证明的形状"——写递归函数顺手的参数，就是对它做归纳顺手的参数。我们的 `add` 对第一个参数递归，所以所有关于 `add` 的归纳都对第一个参数做。选错参数归纳，就像写递归时拆错了参数：不是不能证，是每一步都在逆流游泳。

# 12.3 动手试试
%%%
tag := "vol2-ch12-s7"
%%%



1. *（模仿）结合律。* 在 `namespace Ch12` 里证明 `add_assoc`：`add (add a b) c = add a (add b c)`。提示：对 `a` 归纳（回忆：`add` 对第一个参数递归）；`succ` 分支需要连着 `rw [add]` 三次——分别展开外层、内层、右边——最后用 `ih` 收网。
2. *（主菜）求和公式。* 先定义递归求和 `sumTo n = 0 + 1 + … + n`，再证明闭式公式。数学上标准答案是 `sumTo n = n * (n + 1) / 2`，但 `Nat` 的除法带截断，处理起来全是边角——老手的做法是*把命题乘以 2*，改证 `2 * sumTo n = n * (n + 1)`。提示：`succ` 分支里，`rw [sumTo]` 展开一层递归后，用 `Nat.mul_add` 把 `2 * ((n + 1) + sumTo n)` 分配开，`ih` 就能登场了；收尾需要几次 `Nat.mul_comm` 和逆用 `Nat.mul_add`。
3. *（破坏式）读懂两条报错。* (a) 写 `theorem bad (n : Nat) : add n Nat.zero = n := rfl`，编译，解释为什么 `rfl` 在这里失败、在 `add 0 m = m` 那里却成功。(b) 回到 12.1.1 的 `at` 例子，把 `rw [h1] at h2` 改成 `rw [h1]`，读报错并说出它为什么抱怨。
4. *（创造）尾巴上的空列表。* 证明 `(xs ++ []).length = xs.length`。提示：两条路都通——库里现成的 `List.append_nil`，或者复用我们的 `length_append` 再补一刀。

## 参考解答
%%%
tag := "vol2-ch12-s8"
%%%



*练习 1：*

```lean
namespace Ch12

theorem add_assoc (a b c : Nat) : add (add a b) c = add a (add b c) := by
  induction a with
  | zero => rfl            -- 两边按定义都归约到 add b c
  | succ a ih => rw [add, add, add, ih]

end Ch12
```

*练习 2：* 先跑几个值找找感觉，再上证明。

```
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

#eval sumTo 100                        -- 5050
#eval List.map sumTo [0, 1, 2, 3, 4, 5]  -- [0, 1, 3, 6, 10, 15]

theorem sumTo_mul_two (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      -- 目标：2 * sumTo (n + 1) = (n + 1) * (n + 1 + 1)
      rw [sumTo]
      -- 2 * ((n + 1) + sumTo n) = …
      rw [Nat.mul_add]
      -- 2 * (n + 1) + 2 * sumTo n = …
      rw [ih]
      -- 2 * (n + 1) + n * (n + 1) = (n + 1) * (n + 2)
      -- 下面纯属"把式子掰成同一个形状"的代数体操：
      rw [Nat.mul_comm 2 (n + 1), Nat.mul_comm n (n + 1)]
      -- (n + 1) * 2 + (n + 1) * n = (n + 1) * (n + 2)
      rw [← Nat.mul_add]
      -- (n + 1) * (2 + n) = (n + 1) * (n + 2)
      rw [Nat.add_comm 2 n]
      -- 关门
```

收尾这五步没有任何"数学"，全是交换、结合、分配的搬运——这正是下一章 `ring` 这类自动挡存在的理由。但请先享受亲手掰式子的手感，以后自动挡卡住时你要靠它自救。

*练习 3：* (a) 报错是 "Not a definitional equality: the left-hand side `add n Nat.zero` is not definitionally equal to the right-hand side `n`"。`add` 对第一个参数递归，`n` 是变量时递归卡住、无法归约，所以不定义相等；而 `add 0 m` 的第一个参数是构造子 `Nat.zero`，递归一步到位，定义相等成立。`rfl` 只认定义相等，这就是"白送"与"要证"的分界线。(b) 报错是 "Did not find an occurrence of the pattern `a` in the target expression `b + c = d`"——目标里根本没有 `a`，因为你想改的 `a` 住在假设 `h2` 里，`rw` 默认不看假设，所以要加 `at h2`。

*练习 4：*

```lean
-- 走库里的现成引理
theorem length_append_nil (xs : List α) : (xs ++ []).length = xs.length := by
  rw [List.append_nil]

-- 走我们自己证的 length_append
theorem length_append_nil' (xs : List α) : (xs ++ []).length = xs.length := by
  rw [length_append, List.length_nil, Nat.add_zero]
```

第二条路里 `List.length_nil` 把 `[].length` 变成 `0`，`Nat.add_zero` 收尾。自己证的引理和库里的引理地位完全平等——这就是数学库的生长方式。

# 本章小结
%%%
tag := "vol2-ch12-s9"
%%%



- `rfl` 只认定义相等；需要推理的等式，用 `rw` 与 `induction`。
- `rw [h]` 把 `h` 左边替换成右边，`←` 反向，`at h'` 改假设；改完顺手试一次 `rfl`。
- `rw` 是"查找替换"：不做计算，也不看穿定义；`exact` 和 `show` 接受定义相等，可以补位。
- `calc` 把推导链写成对齐的演算，`=`、`≤`、`<` 可以混排。
- `induction` 按构造子拆分目标并白送归纳假设 `ih`；递归的形状就是证明的形状，对递归作用的参数做归纳。
- 加法交换律由 `add_zero`、`add_succ` 两块垫脚石搭成，零公理依赖。

# 下一站
%%%
tag := "vol2-ch12-s10"
%%%



下一章上自动挡：`simp`、`omega`、`decide` 一键清掉本章的大部分体力劳动。但请先确保本章的练习是你亲手推出来的——只有知道手动挡的每个挡位在哪，自动挡抛锚时你才知道引擎盖该往哪掀。想先喘口气的读者可以直接跳到第 14 章看"测试 vs 证明"的哲学讨论，第 13 章随时欢迎回来补。

```lean
end ChVol2Ch12
```
