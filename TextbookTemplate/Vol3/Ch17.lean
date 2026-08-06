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

#doc (Manual) "第17章 依赖类型：让非法状态不可表示" =>

%%%
tag := "ch-17"
file := "ch-17"
%%%

```lean
namespace ChVol3Ch17
```

> *本章地图*
> - *前置章节*：第 16 章（用"先写程序、外挂定理"的方式验证了插入排序）。如果你跳过了它，只需要知道：我们有一个 `isort : List Nat → List Nat`，外加两条独立证明的定理——`isort_sorted`（输出有序）和 `isort_perm`（输出是输入的排列）。程序是程序，证明是证明，分开存放。
> - *你将学到*：`Fin n`、`Subtype`、`Vector α n` 三件依赖类型工具；把上一章"外挂"的定理搬进类型的"内在风格"；以及这种风格真实收取的"税"。
> - *预计阅读时间*：45 分钟。

先从一个所有程序员都遇到过的事故说起。C 里对长度为 3 的数组写 `a[10]`，是未定义行为；Python 抛 `IndexError`；Java 抛异常。它们的共同点：灾难发生在程序*跑起来之后*。能不能让"越界"连编译都过不去？

第 16 章的办法是"外在"的：程序照写，定理另证。本章换一条路——把性质编进类型本身，让非法的值在类型层面就*不存在*。能做到这一点，靠的是依赖类型（dependent type）：类型可以依赖于值。到目前为止你见过的类型，形状都是固定的：`List Nat` 就是 `List Nat`，跟列表里有几个元素无关。而本章的 `Vector Nat 3` 和 `Vector Nat 4` 是*两个不同的类型*——值 `3` 参与了类型的构成。这个小小的松动带来一场大变革：类型系统从此能谈论"长度""下标界""已排序"这些值层面的性质。它不是数学家的玩具，而是对"什么样的 bug 能在编译期消灭"这个问题的激进回答。

# 17.1 类型里带值
%%%
tag := "vol3-ch17-s1"
%%%



## 17.1.1 Fin n：有限索引让越界在编译期消失
%%%
tag := "vol3-ch17-s2"
%%%



先看一段普通代码在 Lean 里是怎么出事的：

```
def arr : Array Nat := #[10, 20, 30]

#eval arr[1]    -- 20，没问题
-- #eval arr[10]  -- 把注释去掉试试，编译器直接拒绝：
-- error: failed to prove index is valid ...
-- ⊢ 10 < arr.size
```

注意错误信息的最后一行：`⊢ 10 < arr.size`。Lean 的数组索引 `a[i]` 不是"先访问、越界再 panic"的操作，它要求调用方附上一份*证明*：下标在界内。编译器的自动策略能搞定 `arr[1]`（`1 < 3` 一算便知），但 `10 < 3` 证不出来，于是这行代码压根不成立。越界在这里不是运行时灾难，而是类型检查的拒绝。

可是数组长度通常不是写死的常数。一个长度为 `n` 的数组，合法下标是什么？是"小于 `n` 的自然数"。Lean 干脆把这个概念做成一个类型：

```lean
#print Fin
-- structure Fin (n : Nat) : Type
--   Fin.val   : Nat        -- 数值部分
--   Fin.isLt  : val < n    -- 界内证明
```

`Fin n` 就是"自带界内证明的自然数"：一个数值，配一份它小于 `n` 的证明，少一样都构造不出来。有了它，"绝对安全的索引"一句话写完：

```lean
/-- i 的类型自带 i < xs.size 的证明，函数体里什么检查都不用做 -/
def safeGet (xs : Array α) (i : Fin xs.size) : α :=
  xs[i]

#eval safeGet #[10, 20, 30] ⟨2, by decide⟩   -- 30
```

`⟨2, by decide⟩` 里的 `by decide` 就是那份 `2 < 3` 的证明。调用者必须交出证明才能进门——检查被一次性移到了*构造边界*，函数体内则是净土。

现在给你一个诚实的警告，这是本书写作过程中实测踩出来的坑：

```
#eval (3 : Fin 5)   -- 3，符合预期
#eval (7 : Fin 5)   -- 2 ……什么？
```

`Fin` 的数字字面量*不报错，而是取模*：7 mod 5 = 2。这是 Lean 核心库对 `Fin` 字面量的定义行为，设计意图是让 `Fin (n+1)` 上的算术像时钟算术一样自然。也就是说，"非法状态不可表示"在字面量这里有个例外——*真正的防线在 `Fin.mk` 的证明字段和索引操作上*：

```
-- def bad := Fin.mk 7 (by decide : 7 < 5)
-- error: Tactic `decide` proved that the proposition 7 < 5 is false

-- def z : Fin 0 := 0
-- error: failed to synthesize `OfNat (Fin 0) 0`
--   （Fin 0 是空类型，连字面量实例都不提供：连一个合法元素都不存在）
```

从运行时的世界进来怎么办？老规矩：在边界上校验，用 `Option` 表达可能失败：

```lean
def indexAt? (xs : Array α) (i : Nat) : Option α :=
  if h : i < xs.size then some xs[i] else none

#eval indexAt? #[10, 20, 30] 1   -- some 20
#eval indexAt? #[10, 20, 30] 9   -- none
```

`if h : ... then` 这个写法把判定结果命名为假设 `h`，随后 `xs[i]` 直接拿它当证明用。这个模式会贯穿全章：*脏活集中在边界，进了门就是编译期保证。*

## 17.1.2 Subtype：自带证明的值
%%%
tag := "vol3-ch17-s3"
%%%



`Fin` 不是特例，它是一个更一般想法的实例。刚才 `#print Fin` 已经剧透了：它是"值 + 证明"的结构体。Lean 把这个模式直接做成一个类型构造子——Subtype：

```lean
-- {x : α // p x} 读作："一个 x : α，附带 p x 成立的证明"
/-- 非空列表：值 + 非空证明 -/
def NonEmptyList (α : Type) := { xs : List α // xs ≠ [] }
```

回忆第 3 章：取列表头元素用 `head?`，返回 `Option`，调用方到处解包。但在一个*非空*列表上取头，不可能失败——前提是你能让类型系统知道"非空"这件事：

```
/-- 返回类型就是 α：没有 Option，也没有 panic 分支 -/
def NonEmptyList_v1.head : NonEmptyList_v1 α → α
  | ⟨x :: _, _⟩ => x
```

模式匹配里连 `[]` 分支都不用写：`⟨[], h⟩` 要求 `h : [] ≠ []`，这份证明造不出来，所以这个分支在类型层面就不存在。第 5 章学的"穷尽性检查"在这里升级了：不是"你漏了一种情况"，而是"那种情况根本无法表示"。当然，从普通列表进来时，校验照旧发生在边界：

```
/-- 聪明构造器：可能失败，所以返回 Option -/
def NonEmptyList_v2.ofList? (xs : List α) : Option (NonEmptyList_v2 α) :=
  match xs with
  | [] => none
  | x :: t => some ⟨x :: t, by simp⟩   -- simp 能证 x :: t ≠ []

#eval NonEmptyList_v2.ofList? ([] : List Nat)   -- none
#eval NonEmptyList_v2.ofList? [7, 8]            -- some [7, 8]
```

函数式编程社区把这个思想叫作 "parse, don't validate"（解析而非验证）：别在每个函数里防御性地重复检查，而是在数据进入系统的那一刻，把它解析成一个*自带证据的类型*，此后所有代码都在已验证的世界里工作。Subtype 就是这个思想在依赖类型语言里的终极形态。顺带说一句它的代价：两个 subtype 值相等，只要值部分相等（证明部分由证明无关性自动抹平），这要用 `Subtype.ext` 类的引理——日常使用丝滑，做证明时偶尔要多走一步。

# 17.2 长度索引的列表
%%%
tag := "vol3-ch17-s4"
%%%



## 17.2.1 Vector α n：连接时长度相加
%%%
tag := "vol3-ch17-s5"
%%%



Subtype 是"值 + 证明"。把这个想法参数化——让*长度本身*成为类型的一部分——就得到核心库自带的 `Vector α n`：长度为 `n` 的向量。`#print Vector` 会看到它内部依然是"数组 + `size = n` 的证明"，还是 subtype 那一套，只是证明里的 `n` 被提到了类型下标里。

长度进了类型，类型表达式就开始有"算术"了：

```lean
#check Vector.append
-- Vector α n → Vector α m → Vector α (n + m)
```

返回类型是 `Vector α (n + m)`——*加法发生在类型里*。拼接两个向量，编译器替你在类型层面记账：

```lean
def v1 : Vector Nat 2 := #v[1, 2]
def v2 : Vector Nat 3 := #v[10, 20, 30]

#eval v1 ++ v2                     -- { toArray := #[1, 2, 10, 20, 30], size_toArray := _ }
#check (v1 ++ v2 : Vector Nat 5)   -- 通过：类型里的 2 + 3 算出来就是 5
```

`#v[...]` 是 `Vector` 的字面量语法。最后一行值得停一下：标注写的是 `Vector Nat 5`，实际类型是 `Vector Nat (2 + 3)`，编译器接受了，因为 `2 + 3` 和 `5` 算出来是同一个数——这就是第 9 章说的定义相等（"算出来相等"）。类型检查器在这里做了一次*类型级计算*。

长度进类型最直接的好处：一整类"形状错误"从地球上消失。

```lean
/-- 逐元素相加。签名本身就要求两向量等长——
    没有运行时检查，也永远不可能不等长 -/
def vecAdd : Vector Nat n → Vector Nat n → Vector Nat n :=
  Vector.zipWith (· + ·)

#eval vecAdd #v[1, 2, 3] #v[10, 20, 30]
-- { toArray := #[11, 22, 33], size_toArray := _ }

/-- 取头元素：类型写明 n + 1，空向量根本传不进来 -/
def vecHead (v : Vector α (n + 1)) : α :=
  v[0]'(Nat.succ_pos n)   -- 撇号后面是 0 < n + 1 的证明

#eval vecHead #v[10, 20, 30]   -- 10
-- #eval vecHead (#v[] : Vector Nat 0)
-- error: application type mismatch:
--   expected Vector ?m (?m + 1), got Vector Nat 0
```

`vecAdd` 的签名是"类型即规约"的教科书范例。对比一下普通语言：两个列表逐元素相加，长度不等时有的语言静默截断、有的抛异常，总之都是运行起来才知道；在这里，"不等长"是一个类型错误，调用方在编译期就被拦在门外。

这个思路可以继续堆叠。矩阵就是"向量的向量"，两个维度全在类型里：

```lean
/-- 2 行 3 列的矩阵：维度写死在类型中 -/
def m : Vector (Vector Nat 3) 2 := #v[#v[1, 2, 3], #v[4, 5, 6]]

#eval m[0][2]   -- 3
-- def bad : Vector (Vector Nat 3) 2 := #v[#v[1, 2, 3], #v[4, 5]]
-- error: application type mismatch: expected Vector Nat 3, got Vector Nat 2
```

"锯齿状矩阵"（各行长度不一）这种在 NumPy 里要靠运行时报错才发现的数据错误，在这里连写都写不出来。另一个看 `Vector` 的角度也值得一提：长度为 `n` 的向量，本质上就是函数 `Fin n → α`——给它一个合法下标，它还你一个元素。下标类型和长度索引类型，是同一个思想的两种长相。

## 17.2.2 sorted 进类型：带证排序结构体
%%%
tag := "vol3-ch17-s6"
%%%



现在把镜头拉回第 16 章。我们当时的成果长这样：程序 `isort` 是一个东西，定理 `isort_sorted`、`isort_perm` 是另两个东西，三者靠定理陈述里出现的 `isort l` 关联起来。这是*外在风格*（extrinsic）：程序与规约分离，证明外挂。

依赖类型给出另一种包装——把"已排序"从外部定理变成数据的一部分：

```
/-- 已排序列表 = 数据 + 有序证明
    （IsSorted 是第 16 章定义的归纳谓词：空表和单元素表有序，
      首元素不大于次元素且尾部有序则整表有序） -/
structure SortedList where
  data : List Nat
  sorted : IsSorted data

/-- 更强的规约：连"输出是输入的排列"也打包进去 -/
structure SortResult (input : List Nat) where
  output : List Nat
  sorted : IsSorted output
  perm : List.Perm input output
```

然后，第 16 章那两条外挂定理换个包装，就是一个*带证排序函数*：

```
/-- 返回类型本身就是完整规约：输出有序，且是输入的排列 -/
def verifiedIsort (input : List Nat) : SortResult input :=
  ⟨isort input, isort_sorted input, isort_perm input⟩

#eval (verifiedIsort [3, 1, 2]).output   -- [1, 2, 3]
```

盯住 `verifiedIsort` 的类型看：`input → SortResult input`。返回的东西*按构造*就是有序的、且是输入的排列——不需要谁再去"另外证明"什么，类型签名本身就是完整规约。这就是*内在风格*（intrinsic）。

两种风格其实是同一枚硬币的两面：外在风格把证明写成关于程序的定理，内在风格把证明嵌进程序处理的值里，而 Subtype 和结构体让两者自由转换。`verifiedIsort` 的函数体就是把外在定理逐个塞进结构体字段；反过来，取 `.sorted` 字段就还原出原来的定理。第 16 章的证明一行都没白写，只是换了个货架。

这个思想在主流语言里也有弱化的回声，你很可能已经见过：Rust 的 typestate 模式用泛型参数标记"连接已建立/未建立"，让"未握手就发数据"编译不过；TypeScript 的品牌类型（branded type）用交叉类型给 `string` 贴"已校验邮箱"的标签。它们都在模仿同一件事——让类型携带更多关于值的信息，把检查推到编译期。Lean 的依赖类型是这条路的尽头：类型里能放的不只是标签，而是任意值和任意命题的证明。

# 17.3 代价与权衡
%%%
tag := "vol3-ch17-s7"
%%%



## 17.3.1 依赖类型的"税"
%%%
tag := "vol3-ch17-s8"
%%%



内在风格这么好，为什么不是所有人都这么写？因为它收税，而且税率不低。我们诚实一点，把三笔税都摆出来。

*第一笔税：判等太较真。* 类型级计算只认"算出来相等"。`n + m` 和 `m + n` 对人来说显然相等，对类型检查器却是两个不同的表达式：

```
-- def appendSwap (v1 : Vector α n) (v2 : Vector α m) : Vector α (m + n) :=
--   v1 ++ v2
-- error: type mismatch
--   has type Vector α (n + m), expected Vector α (m + n)

/-- 修好的样子：用加法交换律的证明把类型"搬运"过去 -/
def appendSwap (v1 : Vector α n) (v2 : Vector α m) : Vector α (m + n) :=
  (Nat.add_comm n m) ▸ (v1 ++ v2 : Vector α (n + m))
```

`▸` 读作"用这份等式证明改写类型"。逻辑上无懈可击，体验上像跟编译器谈判：你明知道两边相等，还是得找到对的定理、摆在对的位置，有时还得像上面这样手动标注类型帮它推断。依赖类型代码写得越深，这类"证明搬运"越多——这是依赖类型工程化最著名的摩擦点。

*第二笔税：类型推断变难，错误信息变长。* 类型里掺了值之后，编译器要解的方程从"类型对类型"变成"类型对含值的表达式"，推断失败和半途猜出元变量的概率都明显上升——你在本章错误信息里见到的 `?m` 就是它猜不出来时留下的洞。报错的阅读量也随之膨胀：`vecHead #v[]` 的错误要同时解释"值不对"和"类型不对"，普通类型错误一两行说完的事，这里可能是一整屏。我们的经验是：先盯错误信息最后一行（那里通常是最具体的目标），再往回读；实在不行，像上面 `appendSwap` 那样手动标注类型，把编译器该猜的直接告诉它。

*第三笔税：边界永远存在。* 类型里的长度必须是编译期已知的量，可真实数据的长度是运行期才知道的。从用户输入构造一个 `Vector`？只能在边界上"洗"：

```
/-- 运行时数据进入 Vector 世界的唯一入口：校验，或者拒绝 -/
def listToVector? (xs : List α) (n : Nat) : Option (Vector α n) :=
  if h : xs.length = n then
    some ⟨xs.toArray, by simp [h]⟩
  else
    none

#eval listToVector? [1, 2, 3] 3   -- some { toArray := #[1, 2, 3], ... }
#eval listToVector? [1, 2, 3] 5   -- none
```

这没有错——这正是该做的事。但它提醒你：内在风格不能*消灭*检查，只能把检查*推*到系统边界上，然后让边界以内全是净土。

所以我们的诚实建议，也是工业界验证项目的常见做法：*先外在，后内在；边界内在，核心外在。* 默认用第 16 章的外在风格写程序、证定理，迭代快、报错友好；在真正的系统边界——数组索引、协议状态机、硬件接口——用 `Fin`、`Subtype`、`Vector` 把最关键的非法状态挡在类型门外。AWS 的 Cedar 授权策略语言这类工业级验证项目就是这种搭配：核心算法用外在定理验证，关键接口用类型表达不变式。别反过来——一上来就把所有不变式都塞进类型，你会把所有时间花在跟编译器谈判上。

# 动手试试
%%%
tag := "vol3-ch17-s9"
%%%



1. （模仿）写出 `vecLast : Vector α (n + 1) → α`，返回最后一个元素。提示：最后一个下标是 `n`，需要 `n < n + 1` 的证明，`by omega` 够用。

2. （模仿）定义 `EvenNat := { n : Nat // n % 2 = 0 }`，并构造一个值 `four : EvenNat`。证明部分用 `by decide`。

3. （创造）给 `NonEmptyList` 写一个 `length`，但返回类型是 `{ n : Nat // n ≥ 1 }` 而不是 `Nat`——让"非空列表的长度至少为 1"也变成类型级事实。

4. （破坏式）依次制造并解读四个现象：(a) 把 `#eval vecHead (#v[] : Vector Nat 0)` 的注释去掉；(b) 写下 `def bad := Fin.mk 7 (by decide : 7 < 5)`；(c) 把 `appendSwap` 里的 `(Nat.add_comm n m) ▸` 连同类型标注一起删掉；(d) `#eval (7 : Fin 5)`。前三个各是哪一句话在告诉你"非法状态不可表示"？第四个为什么*不是*错误？

5. （思考）`SortResult input` 里 `sorted` 和 `perm` 缺一不可。如果只保留 `sorted`，写一个类型检查能过、但显然在"作弊"的排序函数，并解释它钻了什么空子。

## 参考解答
%%%
tag := "vol3-ch17-s10"
%%%



```
-- 1. vecLast
def vecLast (v : Vector α (n + 1)) : α := v[n]'(by omega)
#eval vecLast #v[10, 20, 30]   -- 30

-- 2. EvenNat
def EvenNat := { n : Nat // n % 2 = 0 }
def four : EvenNat := ⟨4, by decide⟩
#eval four.val   -- 4

-- 3. 带证 length：返回值的类型自带"至少为 1"
def NonEmptyList_v3.length : NonEmptyList_v3 α → { n : Nat // n ≥ 1 }
  | ⟨_ :: t, _⟩ => ⟨t.length + 1, by omega⟩
#eval NonEmptyList_v3.length (⟨[10, 20, 30], by simp⟩ : NonEmptyList_v3 Nat)   -- 3

-- 4. 解读要点
-- (a) "expected Vector ?m (?m + 1), got Vector Nat 0"：
--     类型在告诉你"0 无法写成任何 ?m + 1"，空向量进不了这扇门
-- (b) "decide proved that the proposition 7 < 5 is false"：
--     证明字段造不出来，这个 Fin 值就造不出来
-- (c) "has type Vector α (n + m), expected Vector α (m + n)"：
--     判等不做交换律，数学上相等也要交证明
-- (d) 不是错误：Fin 的数字字面量被定义成取模，7 mod 5 = 2。
--     防线在 Fin.mk 的证明字段和索引操作上，不在字面量上

-- 5. 作弊函数：把输入全部扔掉（_input 的下划线前缀表示"故意不用"）
def cheatSort (_input : List Nat) : { output : List Nat // IsSorted output } :=
  ⟨[], IsSorted.nil⟩   -- 空列表总是有序的，类型通过——这就是 perm 字段存在的理由
```

# 本章小结
%%%
tag := "vol3-ch17-s11"
%%%



- 依赖类型让类型依赖于值：`Fin n` 把"小于 n"编进下标，`{x : α // p x}` 把任意性质编进值，`Vector α n` 把长度编进列表。
- 于是越界索引、空向量取头、不等长向量相加，都从运行时错误变成编译期拒绝——非法状态不可表示。
- 两个诚实的例外要记住：`Fin` 数字字面量取模而不报错；运行时数据进系统时，边界上的校验一个也少不了。
- 内在风格（类型即规约）与外在风格（程序加外挂定理）是同一枚硬币的两面，Subtype 和结构体让两者自由转换。
- 依赖类型收税：判等较真带来"证明搬运"，错误信息变长。实用策略是先外在后内在，把内在风格用在真正的系统边界上。

# 下一站
%%%
tag := "vol3-ch17-s12"
%%%



下一章接入 Mathlib——Lean 社区的统一数学库。本章里 `IsSorted` 靠自己定义、`Nat.add_comm` 靠核心库自带，已经够用；但没人想从零开始证更大块的理论。Mathlib 里是社区多年积累的百万行级现成定理和强力自动化策略，学会搜索和调用它，你的验证能力会立刻上一个数量级。如果只想继续深挖依赖类型，可以先补做本章练习 3 和 5，再回头也不迟。

```lean
end ChVol3Ch17
```
