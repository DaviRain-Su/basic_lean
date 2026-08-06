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

#doc (Manual) "第7章 Functor、Applicative、Monad：驯服副作用" =>

%%%
tag := "ch-07"
file := "ch-07"
%%%

```lean
namespace ChVol1Ch07
```

> *本章地图*
>
> - *前置章节*：第 6 章（类型类）。如果你跳过了它，只需要知道一件事：类型类是一组可以按类型重载的操作，`instance` 为具体类型提供实现，`[Monad m]` 这样的方括号参数表示"这个函数要求 `m` 实现了该接口"。
> - *你将学到*：`Functor`、`Applicative`、`Monad` 三个层层递进的接口分别解决什么重复劳动；`>>=` 如何把"可能失败的步骤"串成流水线；`do` 记法的真面目；用 `Option` 和 `Except` 写出不依赖异常的错误处理。
> - *预计阅读时间*：60 分钟。

先说清楚标题里"副作用"指什么。程序里有用的东西大多不纯粹：可能失败的查询、需要报错的解析、读文件、打日志。在带异常机制的语言里，这些失败从函数的"暗门"溜出来——签名上写着返回 `Nat`，运行时却可能抛你一脸。Lean 是纯函数式语言，没有异常，函数签名必须说实话：可能失败就得把失败写进返回类型（`Option`、`Except`），要跟外界交互就得声明 `IO`。诚实是有代价的：所有调用者都要处理这些包装，样板代码随之而来。本章的三个接口，就是驯服这批样板代码的三代工具。

先诚实预告：这是全书第一卷最难顶的一章。不是因为概念多玄，而是因为它要解决的痛苦你还没真正经历过——只有亲手写过三四层嵌套的 `match` 判空，才会对 `>>=` 感激涕零。所以本章的节奏会很慢：每个概念都按"没有它时代码有多丑 → 有了它之后"的对比推进。第一次看会晕，正常；把每个代码块都敲一遍，晕会自己退掉。

# 7.1 从 map 说起
%%%
tag := "vol1-ch07-s1"
%%%



## 7.1.1 Functor 与 `<$>`：在"盒子"里做运算
%%%
tag := "vol1-ch07-s2"
%%%



从一个具体问题开始：你手里有一个 `Option Nat`，想把里面的数翻倍。注意，不是数本身在盒子里吗？你不能直接对它用 `* 2`，得先拆盒子。上一章之前，你的写法是这样的：

```lean
-- 没有 Functor：每种"盒子"都要手写一遍拆包
def doubleOpt (x : Option Nat) : Option Nat :=
  match x with
  | some n => some (n * 2)
  | none => none

def doubleList (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: xs' => (x * 2) :: doubleList xs'

#eval doubleOpt (some 21)   -- some 42
#eval doubleList [1, 2, 3]  -- [2, 4, 6]
```

发现问题了吗？这两个函数的灵魂是同一件事——"对盒子里的每个值应用 `* 2`"——但因为盒子的形状不同，拆包和重新打包的代码就得各写一遍。`Option` 要处理 `none`，`List` 要递归，明天换成二叉树又得写第三遍。这正是第 6 章类型类要消灭的那种重复：把"在某种盒子里做映射"抽象成一个接口。这个接口叫 `Functor`，它的核心只有一个方法（以下是标准库定义的骨架，真实定义略有扩展）：

```lean
-- 简化展示：标准库中 Functor 类型类的核心
namespace Playground

class Functor (f : Type → Type) where
  map : (α → β) → f α → f β

end Playground
```

注意这个类型类的参数：`f : Type → Type`。它不是某个具体类型，而是一个*类型构造器*——`Option`、`List` 本身还不是装好了东西的类型，`Option Nat` 才是。`Functor` 接口正是架在这个"还差一个参数"的层面上：实例为 `Option` 实现一次，所有 `Option α` 就都有了 `map`。本章三个接口全都工作在 `Type → Type` 这一层，这是它们能对任意元素类型通用的根本原因。

`map` 接受一个普通函数和一个盒子，返回装好新值的盒子。标准库给它配了中缀记法 `<$>`（你可以把它读作"隔着盒子应用"），于是上面两个函数的灵魂终于可以用同一个符号表达：

```lean
-- 有了 Functor：一个符号走遍所有"盒子"
#eval (fun n => n * 2) <$> some 21               -- some 42
#eval (fun n => n * 2) <$> [1, 2, 3]             -- [2, 4, 6]
#eval (fun n => n * 2) <$> (none : Option Nat)   -- none
#eval (· * 2) <$> some 21                        -- some 42（(· * 2) 是匿名函数速记）
```

注意一个细节：`<$>` 从不改变盒子的*形状*。列表原来是三个元素，映射后还是三个；`some` 还是 `some`，`none` 还是 `none`。它只换内容，不动结构——这条直觉（形式化后叫 Functor 定律）保证了你可以放心地把映射串起来，行为和分步写完全一致：

```lean
-- 先乘 2 再加 1：函数组合后进盒子，与分两次进盒子等价
#eval ((· + 1) ∘ (· * 2)) <$> [1, 2, 3]   -- [3, 5, 7]

-- 对别的类型同样成立：盒子是 Option，内容是 String
#eval String.length <$> some "hello"      -- some 5
```

这就是贯穿全章的*盒子比喻*：`Option`、`List` 这类 `Type → Type` 的家伙是盒子，普通函数进不了盒子，`<$>` 替你开箱、应用、封箱。比喻很好用，但我现在就要声明它的第一个失效点：盒子暗示"里面装着东西"，可有些"盒子"装的根本不是东西——本章末尾的 `Except.error` 装的是失败原因，下一章的 `IO` 装的则是一份"行动计划"。比喻能帮你起步，别让它拖住你。

## 7.1.2 Applicative 与 `<*>`：多个盒子的协同
%%%
tag := "vol1-ch07-s3"
%%%



`<$>` 刚上手，马上就会撞上它的天花板：想把*两个* `Option Nat` 加起来。函数 `(· + ·)` 需要两个参数，`<$>` 一次只能开一个盒子。老办法又是嵌套 `match`：

```lean
-- 没有 Applicative：每多一个盒子就多一层嵌套
def addOptsUgly (x y : Option Nat) : Option Nat :=
  match x with
  | none => none
  | some a =>
    match y with
    | none => none
    | some b => some (a + b)

#eval addOptsUgly (some 3) (some 4)   -- some 7
```

两个盒子四层分支，三个盒子就是八层——分支数随盒子数指数膨胀。出路是 `Applicative`：它给 `Functor` 添了两件装备，`pure`（把普通值装进最小的盒子）和 `seq`（中缀 `<*>`，把"盒子里的函数"应用到"盒子里的参数"）。于是柯里化救了场：`(· + ·) <$> x` 得到盒子里还欠一个参数的函数，再 `<*> y` 把第二个盒子喂给它：

```lean
-- 有了 <*>：函数和参数都在盒子里，照样能应用
def addOpts (x y : Option Nat) : Option Nat :=
  (· + ·) <$> x <*> y

#eval addOpts (some 3) (some 4)   -- some 7
#eval addOpts (some 3) none       -- none

-- pure：把普通值装进"最小的盒子"
#eval (pure 5 : Option Nat)         -- some 5
#eval (pure 5 : Except String Nat)  -- Except.ok 5
```

`f <$> x <*> y <*> z` 这个模式可以无限延长，三个盒子照样协同：

```lean
-- 柯里化让 (· + · + ·) 依次吃掉三个盒子
#eval (· + · + ·) <$> some 1 <*> some 2 <*> some 3   -- some 6
```

有一个实现细节值得知道：Lean 中 `E1 <*> E2` 其实是 `Seq.seq E1 (fun () => E2)` 的语法糖——右边的参数被包在 `Unit → f α` 的壳里*延迟求值*。这样安排是为了让那些带副作用的 `Applicative`（比如下一章的 `IO`）能控制"右边的动作何时执行"。对 `Option` 这种纯数据盒子你感觉不到差别，但这个设计说明了一件事：这些接口从第一天起就是为副作用准备的。

顺便交代一下层级关系，这是本章的地图坐标：*每个 `Monad` 都是 `Applicative`，每个 `Applicative` 都是 `Functor`*，能力递增，反之不然。`Functor` 只能改盒子里的值，`Applicative` 能让多个盒子协同，而接下来登场的 `Monad` 多了一项关键能力：让"下一步算什么"取决于"上一步算出了什么"。

# 7.2 Monad：链式组合的艺术
%%%
tag := "vol1-ch07-s4"
%%%



## 7.2.1 bind（`>>=`）的本质：把"可能失败的下一步"串成流水线
%%%
tag := "vol1-ch07-s5"
%%%



考虑一个 `<$>` 和 `<*>` 都解决不了的任务：从列表里取出第 0 个和第 2 个元素，凑成一对。查表用 `xs[0]?`，返回 `Option α`——可能失败。难点在于，第二次查表*本身也返回一个盒子*。如果硬用 `<$>`，你会得到 `Option (Option α)`——盒子里套盒子，还得再拆一层。这不是假设，试一下就知道：

```lean
-- 套娃问题：函数本身返回盒子，<$> 只会再包一层
def nested (xs : List Nat) : Option (Option Nat) :=
  (fun _ => xs[2]?) <$> xs[0]?

#eval nested [1, 2, 3]   -- some (some 3)：两层盒子，不好用
#eval nested [1, 2]      -- some none：失败被裹在里面，连短路都做不到
```

这种"下一步的产出又是一个盒子"的场景，需要一个新操作：先拆第一个盒子，拿到值后直接交给"下一步"（一个返回盒子的函数），让两层盒子摊平成一层。这个操作叫 `bind`，中缀 `>>=`。先看没有它的样子：

```lean
-- 没有 bind：查两次表，嵌套 match 开始膨胀
def firstThirdUgly (xs : List α) : Option (α × α) :=
  match xs[0]? with
  | none => none
  | some first =>
    match xs[2]? with
    | none => none
    | some third => some (first, third)
```

再看有了 `>>=` 的样子：

```lean
-- 有了 >>=：每一步的失败自动短路，只写"成功路径"
def firstThirdBind (xs : List α) : Option (α × α) :=
  xs[0]? >>= fun first =>
  xs[2]? >>= fun third =>
  pure (first, third)

#eval firstThirdBind [1, 2, 3]   -- some (1, 3)
#eval firstThirdBind [1, 2]      -- none
```

值得停下来精读一下 `bind` 的类型：`bind : m α → (α → m β) → m β`。三个部分各有分工——第一个参数 `m α` 是"上一步的产出"，第二个参数 `α → m β` 是"下一步怎么算"（注意它拿到的是拆出来的 `α`，返回的却是整个盒子 `m β`），返回值 `m β` 是摊平后的最终结果。和 `Functor.map` 的类型 `(α → β) → f α → f β` 对比着看最清楚：区别只在函数参数的返回端，`map` 的函数返回裸值 `β`，`bind` 的函数返回盒子 `m β`。就这一点差别，让"下一步的产出由值决定"成为可能，也让"摊平盒子"成为必须。

`>>=` 左边是一个盒子，右边是一个"拿到值之后怎么办"的函数；整条链读起来只剩成功路径，`none` 的传播被收进了 `bind` 的实现里。看看 `Option` 的实例就知道这份"自动"有多朴素（教学复刻版，逻辑与标准库一致）：

```lean
namespace Playground2

-- 简化展示：Monad 类型类的核心方法
class Monad (m : Type → Type) where
  pure : α → m α
  bind : m α → (α → m β) → m β

instance : Monad Option where
  pure x := some x
  bind opt next :=
    match opt with
    | none => none        -- 上一步失败：整条链短路
    | some x => next x    -- 上一步成功：把值交给下一步

end Playground2
```

所谓"短路"不是魔法，就是 `match` 里那个 `none => none` 分支。抽象的好处是：这段判断只写一次，所有的链式调用共享它。

到这里必须声明盒子比喻的*最终失效点*。"盒子"这个词强烈暗示容器，但 `Monad` 不一定是容器：`Option` 的 `bind` 是"失败短路"；列表世界里的对应物 `List.flatMap` 是"对每个元素都分叉一遍再拼平"（Lean 核心库没有为 `List` 注册 `Monad` 实例，所以用本名调用）：

```lean
-- flatMap 与 bind 同型：每个元素派生出一个新列表，最后全部拼平
#eval [1, 2].flatMap fun x => [x, x * 10]   -- [1, 10, 2, 20]
```

而下一章的 `IO` 根本不是装东西的容器——`IO α` 是一份*行动计划*，描述"执行之后会产生一个 `α`"。它们的共同点不在"装"，而在"可以串联"：`>>=` 只承诺把上一个动作的结果喂给下一个动作，至于这个动作是拆容器、分叉还是改变世界，由各自的实例说了算。所以更准确的心智模型是：*Monad 是一种可串联的计算接口*，盒子只是它最好懂的那几个实例。

## 7.2.2 do 记法：写起来像命令式，骨子里是函数式
%%%
tag := "vol1-ch07-s6"
%%%



即使有了 `>>=`，链条一长，`fun x =>` 层层右缩进还是难看。Lean 的答案是 `do` 记法——先给你看成品，再拆开看它的本质：

```lean
-- do 版本：写起来像命令式的顺序代码
def firstThirdFifth (xs : List α) : Option (α × α × α) := do
  let first ← xs[0]?
  let third ← xs[2]?
  let fifth ← xs[4]?
  return (first, third, fifth)

#eval firstThirdFifth [1, 2, 3, 4, 5]   -- some (1, 3, 5)
#eval firstThirdFifth [1, 2, 3]         -- none
```

这段代码看起来像在"依次执行三条语句"，但 Lean 里没有语句，只有表达式。`do` 只是 `>>=` 的语法糖，编译器逐句把它展开。官方教程 *Functional Programming in Lean* 给出的翻译规则可以浓缩成一张表：

:::table +header
*
  * `do` 写法
  * 展开为
*
  * `do E`（只有一句）
  * `E`
*
  * `do let x ← E₁; …`
  * `E₁ >>= fun x => do …`
*
  * `do E₁; …`（不关心结果的语句）
  * `E₁ >>= fun () => do …`
*
  * `do let x := E₁; …`
  * `let x := E₁; do …`（纯绑定，不拆盒子）
*
  * `return x`
  * `pure x`
:::

把上面的函数手工展开，它和 7.2.1 的写法一模一样：

```lean
-- 手工展开：do 就是这样一句句翻译成 >>= 的
def firstThirdFifthExpanded (xs : List α) : Option (α × α × α) :=
  xs[0]? >>= fun first =>
  xs[2]? >>= fun third =>
  xs[4]? >>= fun fifth =>
  pure (first, third, fifth)

#eval firstThirdFifthExpanded [1, 2, 3, 4, 5]   -- some (1, 3, 5)
```

三个细节值得记牢。第一，`←` 和 `:=` 分工不同：`let first ← xs[0]?` 是"执行这个动作，把结果 `first` 绑定为 `α`"；若误写成 `:=`，绑定的就是 `Option α` 这个盒子本身（本章练习里有一题专门让你体验这个错误）。第二，整个 `do` 块本身是一个*表达式*，它的类型就是所在 Monad 的类型——`do` 不是 Lean 的另一种模式，切换了"命令式语义"，而是和任何表达式一样有值、有类型，可以出现在函数体、`if` 分支、`match` 分支里。第三，`do` 不是 IO 专利——它是*所有* Monad 的糖。下一章你会用它写输入输出，但它服务的对象其实是任何实现了 `Monad` 的类型。

# 7.3 用 Option/Except 实战错误处理
%%%
tag := "vol1-ch07-s7"
%%%



`Option` 的短板很明显：失败时只说"没有"，不说"为什么"。`xs[2]?` 返回 `none`，是列表太短还是别的什么问题？不知道。真实工程里你需要*带着原因失败*，这就是 `Except`。标准库中它的定义就是一个朴素的归纳类型（照抄进练习文件记得包 `namespace`，否则与标准库重名）：

```lean
namespace Playground3

inductive Except (ε : Type) (α : Type) where
  | error : ε → Except ε α
  | ok : α → Except ε α
deriving Repr

end Playground3
```

`ε` 是错误信息的类型，`α` 是成功结果的类型。把 7.2.1 的查表函数升级成 `Except` 版，失败立刻有了声音：

```lean
-- 失败时不再只是 none，而是带着一条错误信息
def get (xs : List α) (i : Nat) : Except String α :=
  match xs[i]? with
  | none => .error s!"下标 {i} 越界（列表长度只有 {xs.length}）"
  | some x => .ok x

#eval get ['a', 'b', 'c'] 1   -- Except.ok 'b'
#eval get ['a', 'b', 'c'] 5   -- Except.error "下标 5 越界（列表长度只有 3）"
```

由于 `Except String` 也是 `Monad`，`do` 和 `>>=` 原封不动地适用：链中任何一步 `.error` 都会短路并把错误信息一路带出来。更妙的是，写函数时可以不锁定用哪种 Monad——第 6 章的实例隐式参数在这里大放异彩：

```lean
-- 同一个函数，换个 lookup 就在 Option / Except 之间自由切换
--（.{u, v} 是显式宇宙标注，只为消除一个无害的 linter 警告，可暂时忽略）
def firstThirdG.{u, v} {m : Type u → Type v} [Monad m] {α : Type u}
    (lookup : List α → Nat → m α) (xs : List α) : m (α × α) := do
  let first ← lookup xs 0
  let third ← lookup xs 2
  pure (first, third)

#eval firstThirdG (fun xs i => xs[i]?) [1, 2, 3]   -- some (1, 3)
#eval firstThirdG get [1, 2, 3]                    -- Except.ok (1, 3)
#eval firstThirdG get [1, 2]                       -- Except.error "下标 2 越界（列表长度只有 2）"
```

一次编写，两种错误处理策略随取随用。这就是类型类抽象的真正回报：核心逻辑只写一遍，失败语义作为参数注入。

那工程上怎么选？一条实用经验：*调用方不需要知道失败原因时，用 `Option`*——查表、找最大值这类场景，"没有"本身就是全部信息；*调用方需要根据原因采取行动、或者错误要穿过好几层最终展示给人看时，用 `Except`*——解析、校验、IO 边界都属于这类。拿不准就先写 `Except String`，因为它包含 `Option` 的表达力，降回去只是少一条信息而已。

## 7.3.1 动手试试：写一个带错误信息的解析器
%%%
tag := "vol1-ch07-s8"
%%%



把本章所有装备组装起来，做一个完整可运行的小东西：解析 `"123-456"` 这样的字符串，得到一对 `Nat`；任何一步出错，都给出人能看懂的原因。先写最底层的零件——解析单个自然数。`String.toNat?` 返回 `Option Nat`，我们把它升级成带错误信息的 `Except`：

```lean
-- 把字符串解析成自然数，失败时说出是哪个串出了问题
def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"「{s}」不是自然数"
```

然后主函数按 `-` 切开，逐段解析。`do` 块里还套了一个 `match`：形状不对（没有 `-` 或有多个 `-`）直接报错；形状对了就用 `←` 串联两次解析，任何一次失败都会短路：

```lean
-- 把「123-456」解析成一对 Nat，任何一步失败都给出具体原因
def parsePair (input : String) : Except String (Nat × Nat) := do
  match input.splitOn "-" with
  | [a, b] =>
    let x ← parseNat a    -- 第一个数解析失败就短路
    let y ← parseNat b    -- 第二个数解析失败就短路
    return (x, y)
  | _ => .error s!"格式应该是「数字-数字」，但收到的是「{input}」"
```

成功与失败两种路径都跑一遍（以下是真实输出）：

```lean
#eval parsePair "123-456"   -- Except.ok (123, 456)
#eval parsePair "123-abc"   -- Except.error "「abc」不是自然数"
#eval parsePair "123"       -- Except.error "格式应该是「数字-数字」，但收到的是「123」"
```

回看这个解析器：它一共十几行，却同时处理了"格式错"和"内容错"两类失败，错误信息精确到出错的那一段，成功路径读起来一马平川。用嵌套 `match` 手写同样的逻辑，篇幅至少翻倍，而且每加一段解析就得多缩进一层。更重要的是零件的可复用性：`parseNat` 不依赖 `parsePair`，明天要解析 `"1-2-3"`、坐标、日期，都能拿它继续组装（练习 3 就让你干这件事）。这就是本章标题"驯服"二字的含义——副作用和失败没有被消灭，而是被收编进了类型，由编译器盯着你不许漏处理，而抽象出的接口让每一种失败语义只实现一次。

# 动手试试
%%%
tag := "vol1-ch07-s9"
%%%



1. *（模仿）* 不用 `match`，只用 `<$>` 写 `fstOfTriple : Option (Nat × Nat × Nat) → Option Nat`，取出三元组的第一个分量。提示：函数也可以"隔着盒子"应用——给 `<$>` 喂一个对三元组取第一项的普通函数。

2. *（模仿）* 用 `do` 记法写 `addThree : Option Nat → Option Nat → Option Nat → Option Nat`，把三个可能失败的数加起来；任何一个为 `none` 结果就为 `none`。提示：三次 `←`，一次 `return`。

3. *（创造）* 扩展 7.3.1 的解析器：写 `parseTriple`，把 `"1-2-3"` 解析成 `Nat × Nat × Nat`，格式不对时报错。提示：`splitOn` 的结果用 `[a, b, c]` 模式匹配。

4. *（破坏式练习）* 把 7.2.2 的 `firstThirdFifth` 里第一个 `←` 改成 `:=`：

```
   def firstThirdBroken (xs : List Nat) : Option (Nat × Nat) := do
     let first := xs[0]?
     let third := xs[2]?
     return (first, third)
   
```

   编译，你会得到：`Application type mismatch: The argument first has type Option ?m.4 but is expected to have type Nat`。请用 7.2.2 的知识解释：`:=` 绑定的是盒子本身还是盒中之物？为什么编译器在 `Prod.mk first` 处才报错？

## 参考解答
%%%
tag := "vol1-ch07-s10"
%%%



```lean
-- 练习 1：map 一个取第一项的函数进去
def fstOfTriple (t : Option (Nat × Nat × Nat)) : Option Nat :=
  (fun (a, _, _) => a) <$> t

#eval fstOfTriple (some (1, 2, 3))   -- some 1
#eval fstOfTriple none               -- none

-- 练习 2：三次 ←，任一为 none 即短路
def addThree (x y z : Option Nat) : Option Nat := do
  let a ← x
  let b ← y
  let c ← z
  return a + b + c

#eval addThree (some 1) (some 2) (some 3)  -- some 6
#eval addThree (some 1) none (some 3)      -- none

-- 练习 3：只是 parsePair 的三段版
def parseTriple (input : String) : Except String (Nat × Nat × Nat) := do
  match input.splitOn "-" with
  | [a, b, c] =>
    let x ← parseNat a
    let y ← parseNat b
    let z ← parseNat c
    return (x, y, z)
  | _ => .error "格式应该是「数字-数字-数字」"

#eval parseTriple "1-2-3"    -- Except.ok (1, 2, 3)
#eval parseTriple "1-2"      -- Except.error "格式应该是「数字-数字-数字」"
```

练习 4：`:=` 只做纯绑定，`first` 拿到的是 `Option Nat` 这个盒子本身，而不是拆出来的 `Nat`。所以错误直到 `return (first, third)`——也就是展开后的 `Prod.mk first`——要求一个 `Nat` 却收到 `Option Nat` 时才爆发。这正是 `←` 存在的意义：它替你完成"执行动作并拆包"这一步。

# 本章小结
%%%
tag := "vol1-ch07-s11"
%%%



- `Functor`（`<$>`）解决"隔着盒子应用函数"；`Applicative`（`<*>`、`pure`）解决"多个盒子协同"；`Monad`（`>>=`、`pure`）解决"下一步取决于上一步的结果"。每个 `Monad` 都是 `Applicative`，每个 `Applicative` 都是 `Functor`。
- `>>=` 的本质是把嵌套的拆包判断收进一个实例方法，让链式代码只剩成功路径；`Option` 的 `bind` 就是一句 `none => none` 的短路。
- 盒子比喻只管起步：`Monad` 是"可串联的计算"接口，不一定是容器——`IO` 就是一份行动计划而非盒子。
- `do` 是 `>>=` 的语法糖，对所有 Monad 可用；`←` 执行并拆包，`:=` 只绑定原值，`return` 即 `pure`。
- `Option` 表达"没有结果"，`Except ε α` 额外携带失败原因；配合实例隐式参数 `[Monad m]`，同一套业务逻辑可在两种失败语义间复用。

# 下一站
%%%
tag := "vol1-ch07-s12"
%%%



你已经见过 `IO α` 这个名字好几次了——它是 Lean 里最大的那个 Monad，大到足以装下整个外部世界。第 8 章我们就拆开这份"行动计划"，用它写出第一个真正能读输入、打输出的程序：猜数字游戏。

```lean
end ChVol1Ch07
```
