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

#doc (Manual) "第16章 实战二：验证一个排序算法" =>

%%%
tag := "ch-16"
file := "ch-16"
%%%

```lean
namespace ChVol3Ch16
```

> *本章地图*
> - *前置*：第 14 章（验证工作流：定义 → 陈述 → 证明）与第 15 章（列表引理的归纳套路）。如果你跳过了它们，只需要知道：`induction` 策略按归纳类型的构造子拆目标，`simp`、`rw`、`exact` 是我们手头的常规武器。
> - *你将学到*：把"排序算法是正确的"这句人话翻译成两条 Lean 定理；自定义一个归纳谓词 `IsSorted` 并做归纳证明；用核心库的 `List.Perm` 表达"排列"；亲历一次"归纳假设不够强"的真实卡壳。
> - *预计阅读时间*：60–75 分钟。这是全书代码量最大的一章，建议打开 VS Code 跟着敲。

第 14 章结尾我们立过一个约：要拿下一个真实算法的完整正确性证明。现在到了兑现的时候。

先想清楚敌人是谁。给你一份几百行的排序代码，问你"它对吗"，你会怎么答？跑几组测试？测试只能证明"这几组输入没炸"。审查代码？眼睛会骗人。这一章我们走第三条路：*把"对"本身写成数学命题，然后让 Lean 内核替我们检查证明*。完成时，你将拥有一个不带任何 `sorry` 的定理：对所有可能的输入列表，插入排序的输出既有序、又不多不少正好是输入的排列。测试覆盖不了无穷，证明可以。

# 16.1 插入排序的实现
%%%
tag := "vol3-ch16-s1"
%%%



验证的第一步不是证明，而是把程序写出来——而且要写得"好证"。

回忆一下插入排序的算法：从头到尾遍历列表，每拿到一个新元素，就把它插进已经排好序的那一段里的正确位置。函数式写法里，这件事拆成两个函数再自然不过：一个负责"插入"，一个负责"遍历"。

## 16.1.1 insert 与 insertionSort 的 Lean 4 实现
%%%
tag := "vol3-ch16-s2"
%%%



```lean
/-- 把 n 插入一个（假定已排序的）列表 -/
def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | h :: t => if n ≤ h then n :: h :: t else h :: insertSorted n t

/-- 插入排序：逐元素把头部插进已排序的尾部 -/
def isort : List Nat → List Nat
  | [] => []
  | h :: t => insertSorted h (isort t)
```

两行模式匹配，就是全部实现。`insertSorted` 遇到空列表直接返回单元素列表；遇到非空列表就比较 `n` 和表头 `h`：`n` 更小就插到最前面，否则保留 `h`、递归往尾巴里插。`isort` 则是标准的"对尾部递归、再处理头部"结构。

为什么这样写而不是尾递归加累加器？因为我们要对它做归纳证明，而*证明的形状跟着代码的形状走*。这种"最朴素、最贴近数学定义"的写法，递归结构恰好就是列表的构造结构，后面 `induction` 策略拆出来的目标会和代码分支一一对齐。先证明朴素版、再证明优化版等价，是验证工程的标准分工——第 15 章的反转对合已经演过一次。

老规矩，先跑起来再说：

```lean
#eval isort [3, 1, 4, 1, 5, 9, 2, 6]
-- [1, 1, 2, 3, 4, 5, 6, 9]

#eval isort ([] : List Nat)
-- []

-- 但 insertSorted 单独拎出来用，是有前提的：
#eval insertSorted 5 [1, 9, 2]
-- [1, 5, 9, 2]  ← 输入无序，输出也无序
```

程序能跑，测试看起来也对。但"看起来对"就是我们这一章要消灭的东西。注意 `insertSorted` 的契约里藏着一个微妙之处，最后一条 `#eval` 把它暴露了：它只在*输入已排序*的前提下保证输出有序。这个"前提"待会儿会成为我们引理陈述里的假设，也是证明中最容易翻车的地方。

# 16.2 陈述"正确"的两半
%%%
tag := "vol3-ch16-s3"
%%%



现在来到本章最反直觉、也最重要的一步：*先写定理，再写引理，最后才写证明*。

这跟写普通程序的顺序刚好相反。写程序时你习惯从底层函数往上搭；写验证时，最高效的做法是先把终点钉死——把"正确"这个模糊的词逼成一个具体的类型，然后倒推：要证出它，我需要哪些引理？每个引理又需要什么？这一步叫"规范驱动"，是验证工程师和普通程序员思维方式最大的分水岭。

"排序正确"拆成两半，缺一不可：

1. *输出有序*：`isort l` 是一个排好序的列表。
2. *输出是输入的排列*：元素一个不多、一个不少，只是换了顺序。

为什么两半都要？只证第一半，`isort l := []` 永远返回空列表，"有序"成立，可它把你的数据全弄丢了。只证第二半，`isort l := l` 恒等函数完美保持排列，可它根本没排序。单独成立的每一半都有"作弊实现"能通过，合起来才锁死了真正的排序。这个拆法不是 Lean 发明的——Software Foundations 系列教材里的排序验证用的正是同样的结构。

把终点写成 Lean，就是一个合取命题：`IsSorted (isort l) ∧ List.Perm l (isort l)`。但 `∧` 左边的 `IsSorted` 此刻还不存在，需要我们自己定义（第 14 章翻译规范时已给它画过像，这里正式动手）；右边的 `List.Perm` 核心库已经备好。接下来两节分别把这两半填上——每造好一个零件，终点就离我们近一步。

## 16.2.1 Sorted：结果是有序的
%%%
tag := "vol3-ch16-s4"
%%%



什么叫"一个列表是有序的"？你可能会想：对每个相邻元素对，前者 ≤ 后者。这个思路没错，但在 Lean 里把"对每个相邻对"写成命题有点绕。更顺手的工具是*归纳谓词*：不描述"有序列表长什么样"，而是规定"有序列表怎么造出来"。

```lean
/-- "列表已排序"谓词：三条构造规则 -/
inductive IsSorted : List Nat → Prop
  | nil : IsSorted []
  | single (x : Nat) : IsSorted [x]
  | cons {x y : Nat} {ys : List Nat} :
      x ≤ y → IsSorted (y :: ys) → IsSorted (x :: y :: ys)
```

读法：空列表有序；单元素列表有序；如果 `y :: ys` 有序、且 `x ≤ y`，那么 `x :: y :: ys` 也有序。三条规则穷尽了所有"造出有序列表"的方式——这就像给"有序"这个词颁发出生证明：每个有序列表都能追溯到一串构造子的应用。

为什么自定义而不是用库里的？Mathlib 里有现成的 `List.Sorted`（基于 `List.Pairwise` 定义），但引用它会把本章和具体库版本绑在一起。三条构造子的归纳谓词只有十行，完全不依赖任何库，而且证明起来"拆构造子"的手感与我们的归纳证明严丝合缝。教学上的便宜和工程上的稳定，这次站在同一边。

先手动验算一下这个谓词确实表达了我们的直觉：

```
-- [1, 2, 3] 有序：从尾往头逐步构造
example : IsSorted [1, 2, 3] :=
  IsSorted.cons (by omega)            -- 1 ≤ 2，且 [2, 3] 有序
    (IsSorted.cons (by omega)         -- 2 ≤ 3，且 [3] 有序
      (IsSorted.single 3))

-- 反例：这个类型根本造不出居民
-- example : IsSorted [2, 1] := ...   -- 无解：2 ≤ 1 没有证明
```

第二行注释里的例子值得停留一秒：`IsSorted [2, 1]` 这个类型是*空类型*——没有任何项。类型检查器拒绝它的方式不是报错"列表无序"，而是"你拿不出 `2 ≤ 1` 的证明"。命题即类型，在这里不是口号，是手感。

零件齐了，现在把终点钉死——注意我们一行证明都还没写，先把"合同"签了：

```
-- 本章的终点（sorry 是"待填的洞"，本章最后会消灭它）
theorem insertionSort_correct (l : List Nat) :
    IsSorted (isort l) ∧ List.Perm l (isort l) := by
  sorry
```

`List.Perm` 来自核心库，类型检查通过，只有编译器幽幽地警告一句 `declaration uses 'sorry'`：洞我看见了，你记着填。这就是规范驱动的工作方式——定理陈述本身就是任务清单。

倒推第一半。终点要的是 `IsSorted (isort l)`。`isort` 的递归结构是"先排尾巴、再插头部"，所以对 `l` 归纳时，归纳假设给我们"尾巴排好序了"，缺口只剩一步：*往有序列表里插一个元素，结果依然有序*。这就是本章的核心引理，同样先签声明：

```
-- 目标引理：插入保持有序（注意前提：输入 l 必须已排序）
theorem insert_sorted (n : Nat) :
    ∀ (l : List Nat), IsSorted l → IsSorted (insertSorted n l) := by
  sorry
```

证它。（在同一个文件里跟着敲的读者：写正式版之前，先把上面带 `sorry` 的占位声明删掉，否则 Lean 会抗议名字重复——下同。）这个证明是本章最长的一段代码，第一次看会晕，正常——它晕的原因很具体：`insertSorted` 的递归在 `else` 分支里，而 `else` 分支里又有一次 `if` 比较，所以证明必须在同一层做*两轮*分情形讨论。我们逐块拆：

```lean
theorem insert_sorted (n : Nat) :
    ∀ (l : List Nat), IsSorted l → IsSorted (insertSorted n l) := by
  intro l
  induction l with
  | nil => intro _; exact IsSorted.single n
  | cons h t ih =>
    intro hs
    simp only [insertSorted]
    by_cases hnh : n ≤ h
    · -- n ≤ h：插在表头，直接套用 cons 构造子
      rw [if_pos hnh]
      exact IsSorted.cons hnh hs
    · rw [if_neg hnh]
      cases t with
      | nil =>
        -- 只剩 h 一个元素：[h, n]，需要 h ≤ n
        exact IsSorted.cons (Nat.le_of_not_ge hnh) (IsSorted.single n)
      | cons y ys =>
        simp only [insertSorted]
        by_cases hny : n ≤ y
        · rw [if_pos hny]
          have hys : IsSorted (y :: ys) := by
            cases hs with | cons _ h2 => exact h2
          exact IsSorted.cons (Nat.le_of_not_ge hnh) (IsSorted.cons hny hys)
        · rw [if_neg hny]
          have hxy : h ≤ y := by
            cases hs with | cons h1 _ => exact h1
          have hys : IsSorted (y :: ys) := by
            cases hs with | cons _ h2 => exact h2
          have ih' : IsSorted (y :: insertSorted n ys) := by
            have h3 := ih hys
            simp only [insertSorted] at h3
            rwa [if_neg hny] at h3
          exact IsSorted.cons hxy ih'
```

三个值得停下来消化的点：

*第一，`cases hs` 是反向使用归纳谓词。* 构造 `IsSorted` 时用构造子，拆解 `IsSorted` 假设时用 `cases`。因为 `hs : IsSorted (h :: y :: ys)` 只可能由 `cons` 构造出来（另外两条规则形状对不上），`cases hs` 直接把构造时存进去的两个证据——`h ≤ y` 和 `IsSorted (y :: ys)`——原封不动吐还给我们。归纳类型是"只进不出"的封装，`cases` 是开箱器。

*第二，归纳假设 `ih` 的用法很讲究。* 它是对 `t = y :: ys` 这条尾巴说的：只要 `y :: ys` 有序，`insertSorted n (y :: ys)` 就有序。所以用之前必须先上交前提 `hys`，再把结论里那层 `insertSorted` 的定义展开（`simp only ... at h3`）、按本轮的分支条件 `hny` 改写，才能得到我们需要的形状。假设不是免费的，得先"喂"它要的东西。

*第三，`Nat.le_of_not_ge` 负责把否定翻回肯定。* `hnh : ¬ n ≤ h` 在 `Nat` 上就等价于 `h ≤ n`（自然数全序，不大于即小于等于）。这类"把 `by_cases` 的否定分支翻译回正向事实"的小引理，是算术证明里的固定配角。

核心引理到手，第一半主定理只剩三行——这就是"引理选对，主定理白送"：

```lean
theorem isort_sorted (l : List Nat) : IsSorted (isort l) := by
  induction l with
  | nil => exact IsSorted.nil
  | cons h t ih => exact insert_sorted h (isort t) ih
```

归纳假设 `ih` 说"尾巴排好序了"，`insert_sorted` 说"往有序列表里插元素还保持有序"。两块拼图咔嚓一声合上。

## 16.2.2 Permutation：结果是原输入的排列
%%%
tag := "vol3-ch16-s5"
%%%



第二半：不丢元素、不多元素。怎么表达"两个列表包含同样的元素，只是顺序不同"？

核心库已经替我们定义好了，叫 `List.Perm`。它也是一个归纳谓词，思想和我们手写的 `IsSorted` 一模一样，只是构造子不同。四条构造规则，用 `#check` 请出来见个面：

```lean
#check @List.Perm.nil    -- [].Perm []：空列表与自身是排列
#check @List.Perm.cons   -- l₁.Perm l₂ → (x :: l₁).Perm (x :: l₂)：两边续上同一头部
#check @List.Perm.swap   -- (y :: x :: l).Perm (x :: y :: l)：交换前两个元素
#check @List.Perm.trans  -- l₁.Perm l₂ → l₂.Perm l₃ → l₁.Perm l₃：排列可以传递
```

任何一个"只是顺序不同"的列表对，都能用这四条规则搭桥连通——这正是"排列"这个词被形式化之后的样子。

这次的证明比 `IsSorted` 那边轻松不少，因为 `List.Perm` 的构造子几乎是为 `insertSorted` 的分支量身定做的：

```lean
theorem insert_perm (n : Nat) (l : List Nat) :
    List.Perm (n :: l) (insertSorted n l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    simp only [insertSorted]
    by_cases hnh : n ≤ h
    · rw [if_pos hnh]
      -- 改写后两边一模一样，rw 顺手用 refl 把这个自反目标关掉了
    · rw [if_neg hnh]
      -- n :: h :: t  ↔  h :: n :: t  ↔  h :: insertSorted n t
      exact List.Perm.trans (List.Perm.swap h n t) (List.Perm.cons h ih)
```

读一下 `else` 分支这一行，它是整个证明里最漂亮的一步。我们要连接 `n :: h :: t` 和 `h :: insertSorted n t`，中间搭一座桥：先用 `swap` 把前两个元素交换成 `h :: n :: t`，再用 `cons` 在归纳假设 `ih : Perm (n :: t) (insertSorted n t)` 的两边同时加上头部 `h`。`trans` 把两段焊起来。一次交换、一次续头、一次传递——排列证明的全部招式。

主定理照旧是归纳加引理：

```lean
theorem isort_perm (l : List Nat) : List.Perm l (isort l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    -- l = h :: t  ↔  h :: isort t  ↔  insertSorted h (isort t) = isort l
    exact List.Perm.trans (List.Perm.cons h ih) (insert_perm h (isort t))
```

两半都齐了。组装：

```lean
theorem insertionSort_correct (l : List Nat) :
    IsSorted (isort l) ∧ List.Perm l (isort l) :=
  ⟨isort_sorted l, isort_perm l⟩
```

注意这次连 `by` 都不需要——合取命题的证明项就是一对证明项，匿名构造子 `⟨_, _⟩` 直接把它们打包。定理证明写到深处，策略模式和平凡的函数调用之间并没有墙。

最后做个体检。Lean 里有一条专门用于"你到底信了什么"的命令：

```lean
#print axioms insertionSort_correct
-- 'insertionSort_correct' does not depend on any axioms
```

"不依赖任何公理"——连 Lean 数学的出厂三件套（命题外延、选择公理、商类型良定义）都没用到，因为整条证明链从头到尾是纯粹构造性的：归纳、分情形、构造子。这个命令真正要盯的是黑名单：如果输出里出现 `sorryAx`，说明某处留了 `sorry` 的洞，证明不算数。我们的输出干干净净——这份排序算法，证完了。

# 16.3 组装与复盘
%%%
tag := "vol3-ch16-s6"
%%%



## 16.3.1 把两半拼起来，复盘验证工程师的完整心路
%%%
tag := "vol3-ch16-s7"
%%%



回头俯瞰整章，从需求到定理我们走过的路是：

```
"排序要对"
  ↓ 逼问：什么叫"对"？
有序 ∧ 排列                      ← 规范（specification）
  ↓ 分别倒推：主定理的归纳缺哪一步？
insert_sorted, insert_perm      ← 引理（lemmas）
  ↓ 引理又缺什么？
IsSorted 的定义、cases 拆解、    ← 定义与局部推理
by_cases 分情形、Perm.trans 焊接
  ↓
代码与证明同时成型              ← 内核逐行验收
```

值得强调的还是那个顺序：*规范先行，引理倒推，证明殿后*。如果你是按"先写 `insert_sorted` 的证明试试看"的顺序硬闯，大概率会在分情形的泥沼里迷路，不知道自己离终点还有多远。先把整张地图画出来，每一段路才有意义。

现在诚实一下：这个证明里最费劲的是哪一步？

不是看起来最长的 `insert_sorted` 主体，而是 `insert_sorted` 里那个不起眼的 `ih'`——从归纳假设里榨出 `IsSorted (y :: insertSorted n ys)` 的那四行。卡壳的原因很经典：*归纳假设只对"整条尾巴 `t`"发言，而我们的目标却是在 `t` 被拆成 `y :: ys` 之后的语境里*。`induction l` 生成的 `ih` 绑死在 `t` 上，一旦 `cases t` 拆开了它，`ih` 里说的还是 `y :: ys` 这个整体——形状对得上，但里面那层 `insertSorted` 没有展开，直接 `exact` 会被内核拒收。解决手法你看到了：先 `simp only [insertSorted] at h3` 把假设里的定义展开，再 `rw [if_neg hny] at h3` 按分支条件改写。*改假设和改目标同样重要*，新手只盯着 Infoview 底部的目标，老手会同时经营假设列表。

还有一处隐蔽的坑，本章用写法规避了、但你独立复现时多半会踩：`insert_sorted` 的陈述里 `∀ (l : List Nat)` 必须写在 `by` 之前、并且 `intro l` 之后再归纳。如果写成先 `intro n l hs` 再 `induction l`，归纳假设会被 `hs` 的形状绑死——这就是江湖人称"归纳假设不够强"的头号病例。病根永远是同一个：*归纳之前引入语境的东西越少，归纳假设就越通用*。遇到归纳卡壳，先问自己一句：我是不是引入得太早了？

这些不是理论课上能学到的手感，是验证工程师的伤疤。好消息是：每种伤疤只会疼一次，下次你见到 `cases` 拆碎了归纳假设、或 `hs` 提前进了语境，身体会先于大脑反应过来。

最后再回头看一眼那份"合同"本身的价值。`IsSorted (isort l) ∧ List.Perm l (isort l)` 里没有一个字提到"插入"——把 `isort` 换成选择排序、归并排序，这份规范原封不动依然成立。这就是规范与实现分离的红利：规范是对外的承诺，证明是对内的功课，明天你写一个快十倍的排序算法，要做的不是改合同，而是为新实现重新功课一遍本章的两条引理。验证工程师真正交付的产品不是某个证明，而是这份可以被无限次重新兑现的承诺。

# 动手试试
%%%
tag := "vol3-ch16-s8"
%%%



1. *（模仿）保持长度。* 证明插入不丢不多元素的"穷人版"——长度守恒：`theorem insert_length (n : Nat) (l : List Nat) : (insertSorted n l).length = l.length + 1`。对 `l` 归纳，分情形用 `by_cases`，算术收尾试试 `omega`。

2. *（模仿）整体长度。* 用上一题证 `theorem isort_length (l : List Nat) : (isort l).length = l.length`。注意这个结论其实能由 `isort_perm` 加上 `List.Perm.length_eq` 免费推出——在 VS Code 里 `#check @List.Perm.length_eq` 看看，体会"引理复用"和"重证一遍"的差别。

3. *（创造）有序列表的尾巴仍有序。* 证明反演引理：`theorem IsSorted.tail {x : Nat} {xs : List Nat} : IsSorted (x :: xs) → IsSorted xs`。提示：对假设做 `cases`，单元素和 cons 两种情形分别对应哪条构造子？这个引理其实能帮我们把 `insert_sorted` 里的两处 `cases hs` 写得更短。

4. *（破坏式）给内核递假证。* 新建一个文件，写下 `example : IsSorted [3, 1] := IsSorted.cons (by decide) (IsSorted.single 1)`。编译，读错误信息：`decide` 策略失败时说了什么？再把 `(by decide)` 改成 `(by omega)`，错误信息又有什么不同？最后把 `[3, 1]` 换成 `[1, 3]` 让证明通过。通过这三连，你其实亲手摸了一遍"空类型无居民"的含义。

5. *（破坏式）制造卡壳。* 把 `insert_sorted` 的证明里 `cases t with` 整段删掉，在 `rw [if_neg hnh]` 之后直接写 `exact IsSorted.cons (Nat.le_of_not_ge hnh) (ih hs)`。Infoview 会报什么错？为什么 `ih hs` 在这里类型不匹配——`hs` 和 `ih` 各自期待的形状是什么？把错误信息逐行读通，比背十条策略都长功力。

# 参考解答
%%%
tag := "vol3-ch16-s9"
%%%



```
-- 第 1 题
theorem insert_length (n : Nat) (l : List Nat) :
    (insertSorted n l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [insertSorted]
    by_cases hnh : n ≤ h
    · rw [if_pos hnh]; rfl
    · rw [if_neg hnh]; simp [List.length_cons, ih]

-- 第 2 题（归纳版）
theorem isort_length (l : List Nat) : (isort l).length = l.length := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [isort, insert_length, ih]
-- 免费版（注意 length_eq 的方向是"输入侧 = 输出侧"，要用 symm 掉头）：
-- theorem isort_length' (l : List Nat) : (isort l).length = l.length :=
--   (isort_perm l).length_eq.symm

-- 第 3 题
theorem IsSorted_v1.tail {x : Nat} {xs : List Nat} :
    IsSorted_v1 (x :: xs) → IsSorted_v1 xs := by
  intro h
  cases h with
  | single _ => exact IsSorted_v1.nil
  | cons _ h2 => exact h2
```

第 4 题：`decide` 报错 `Tactic 'decide' proved that the proposition 3 ≤ 1 is false`——它真的把 `3 ≤ 1` 的判定过程跑了一遍，然后诚实宣布"这是假的"；`omega` 报的则是 `could not prove the goal: No usable constraints found`，因为它擅长从线性算术约束里找矛盾，而一个孤立为假的原子命题没有给它任何可推演的约束。两种失败的气质不同：`decide` 是"算过了，是假"，omega 是"无米下锅"。第 5 题：错误是 `Application type mismatch`——`ih hs` 里 `hs` 的类型是 `IsSorted (h :: t)`，而 `ih` 期待的前提类型是 `IsSorted t`，连归纳假设这关都过不去。就算你先用第 3 题的 `IsSorted.tail` 把 `hs` 削成 `IsSorted t` 喂进去，`ih` 吐出的也只是 `IsSorted (insertSorted n t)`，而目标要的是 `IsSorted (h :: insertSorted n t)`——外层还缺一层 `h ≤ 表头` 的证据，而 `Nat.le_of_not_ge hnh` 给你的是 `h ≤ n`，牛头不对马嘴。`cases t` 不是可有可无的仪式感：只有把 `t` 拆出表头 `y`，`insertSorted` 的下一层 `if` 才暴露出来，`h ≤ y` 这条证据才有着落。


# 本章小结
%%%
tag := "vol3-ch16-s10"
%%%



- "排序正确"= 输出有序 ∧ 输出是输入的排列，两半各有作弊实现能单独通过，合起来才锁死真排序。
- 验证的思考顺序是规范驱动：先钉死终点定理，再倒推引理，最后写证明。
- 自定义归纳谓词 `IsSorted` 用三条构造规则定义"有序"；构造用构造子，拆解用 `cases`。
- `List.Perm` 是核心库自带的排列谓词，`swap` + `cons` + `trans` 三板斧足以拿下插入排序。
- `#print axioms` 是证明的体检报告：见到 `sorryAx` 就是没证完。

# 下一站
%%%
tag := "vol3-ch16-s11"
%%%



这一章的风格有个名字：*外在验证*（extrinsic verification）——程序是程序，定理是定理，两者用 `isort` 这个名字拴在一起。但 Lean 的类型系统还有另一条路：把"有序"直接写进返回类型，让排序函数*天生*携带正确性证明，根本不存在"忘了证"的可能。第 17 章我们走这条"内在风格"的路，见识 subtype、`Fin` 和 `Vector` 如何让非法状态在类型层面不可表示。等不及想跳读的读者，可以先翻第 17 章开头对比两种风格的同一段排序代码；想先把本章证明手感练熟的，回头把第 15 章的列表引理用本章的 `cases`-拆解手法重写一遍，会有新发现。

```lean
end ChVol3Ch16
```
