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

#doc (Manual) "第6章 多态与类型类：一份代码，多种类型" =>

%%%
tag := "ch-06"
file := "ch-06"
%%%

```lean
namespace ChVol1Ch06
```

> *本章地图*
> - *前置章节*：第 3~5 章（值与函数、结构体、归纳类型、递归）。如果你跳过了它们，只需要知道：`def` 定义函数、`structure` 打包字段、`inductive` 定义"多选一"的类型、`match` 按构造子拆数据、`#eval` 就地求值。
> - *你将学到*：用 `{α : Type}` 写出对任意类型通用的函数；`Type : Type 1 : Type 2` 这套"套娃"是怎么回事；用 `class`/`instance`/`deriving` 给类型"装接口"；`Inhabited`、`Append`、`HAdd` 等常用类型类的地图。
> - *预计阅读时间*：约 40 分钟（含练习）。

先看一段让人不舒服的代码。假设你想把"一个函数施加两次"这件事写下来：对自然数写一遍，对字符串又写一遍。

```lean
def applyTwiceNat (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def applyTwiceString (f : String → String) (x : String) : String := f (f x)

#eval applyTwiceNat (· + 1) 0            -- 2
#eval applyTwiceString (· ++ "!") "go"   -- "go!!"
```

把两个函数并排放，你会发现它们的函数体*一模一样*：都是 `f (f x)`。唯一的差别在类型标注里。程序员的直觉此刻应该拉响警报：凡是复制粘贴只改类型的地方，八成有抽象的机会。能不能只写一次，让 `Nat`、`String`、还有明天才会出现的新类型都能用？

答案是能，而且这正是本章上半场的主题。

# 6.1 参数多态
%%%
tag := "vol1-ch06-s1"
%%%



## 6.1.1 `{α : Type}` 隐式参数：写一个对所有类型通用的 identity 和 compose
%%%
tag := "vol1-ch06-s2"
%%%



把"类型"也当作参数传进去，就得到了通用版本：

```lean
def applyTwice {α : Type} (f : α → α) (x : α) : α := f (f x)

#eval applyTwice (· + 1) 0            -- 2
#eval applyTwice (· ++ "!") "go"      -- "go!!"
```

逐块拆解这个签名：

- `{α : Type}` 读作"对任意类型 `α`"。希腊字母命名类型参数是 Lean 社区的惯例，就像数学里用 *x* 表示未知数。
- 花括号 `{}` 表示这是一个*隐式参数*（implicit argument）：调用时你不用写它，Lean 会从后面的实参反推出来。`applyTwice (· + 1) 0` 里，`0 : Nat`，所以 `α = Nat`；第二行里 `"go" : String`，所以 `α = String`。
- 剩下的 `f` 和 `x` 是普通参数，用圆括号，照旧。

万一 Lean 推不出来，或者你想手动指定，可以按名字给：`applyTwice (α := Int) (· + 1) 0`。隐式参数不是消失了，只是默认由编译器代劳。

再看两个教科书级别的例子：什么都不做的 `identity`，和把两个函数串起来的 `compose`。

```lean
def identity {α : Type} (x : α) : α := x

#eval identity 42                  -- 42
#eval identity "hello"             -- "hello"
#eval identity (α := Int) (-3)     -- -3（显式指定类型参数）

def compose {α β γ : Type} (g : β → γ) (f : α → β) (x : α) : γ := g (f x)

#eval compose Nat.succ (· * 2) 3            -- 7
#eval compose String.length (· ++ "!") "hi" -- 3
```

`compose` 一次引入了三个类型参数。注意第二行：`α = String`、`β = String`、`γ = Nat`，三个参数各推各的，互不干扰。

多态和前几章的递归可以自由组合。下面这个"列表长度"对任何元素的列表都成立：

```lean
def myLength {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: ys => Nat.succ (myLength ys)

#eval myLength [2, 3, 5, 7]   -- 4
#eval myLength ["only"]       -- 1
```

隐式推断也有碰壁的时候。`#eval identity []` 会被拒绝：

```
#eval identity []
-- don't know how to synthesize implicit argument `α`
--   @identity (List ?m.3) []
```

空列表里没有元素，Lean 无从猜测 `α`。报错里的 `?m.3` 是一个"没填上的空"（元变量），读法就是"此处类型未知"。补救办法就是上一段学的两招：标注类型 `identity ([] : List Int)`，或按名给参 `identity (α := List Int) []`。这个报错以后会见很多次，现在认识它，以后就是老朋友。

另外，我们自己写的 `compose` 在标准库里叫 `Function.comp`，还配了中缀运算符 `∘`：

```
#eval (Nat.succ ∘ (· * 2)) 3   -- 7
#check @Function.comp
-- @Function.comp : {α : Sort u_1} → {β : Sort u_2} → {δ : Sort u_3} → ...
-- 注意到没？标准库连宇宙层级都参数化了（Sort u），比我们的教学版更通用。
```

这里藏着一个容易忽略但极其重要的事实：`myLength` 的函数体*不能碰列表里的元素*。它不知道 `α` 是什么，所以不能对元素做加法、拼接、比较——除了数个数，它什么都干不了。这听起来是限制，其实是保证：正因为多态函数对 `α` 一无所知，你看到 `List α → Nat` 这个签名时，就能断定它不会偷偷篡改元素。类型签名越通用，函数能干的"坏事"越少——这是参数多态送给你的免费推论。

## 6.1.2 宇宙：`Type` 套娃是怎么回事
%%%
tag := "vol1-ch06-s3"
%%%



细心的你会问：我们一直写 `{α : Type}`，那 `Type` 本身的类型是什么？问 Lean：

```lean
#check Nat        -- Nat : Type
#check Type       -- Type : Type 1
#check Type 1     -- Type 1 : Type 2
#check Type 2     -- Type 2 : Type 3
```

套娃出现了：`Type` 住在 `Type 1` 里，`Type 1` 住在 `Type 2` 里，无穷无尽。这一摞东西叫*宇宙*（universe）。另外提一句：命题的世界 `Prop` 是第 0 层，写作 `Sort 0`；`Type` 其实是 `Type 0` 的别名，也就是 `Sort 1`。本章只需要记住 `Type : Type 1` 这条主链。

为什么要分层？一句话版本：如果允许 `Type : Type`，"类型的类型是它自己"，就能构造出罗素悖论式的自指类型，进而证明出假命题，整个逻辑大厦地基塌陷（严格版叫 Girard 悖论）。分层就是立法禁止套娃：每层只能谈下一层，不许谈自己。日常编程你几乎碰不到高层宇宙——`Nat`、`String`、你写的所有数据结构都在 `Type` 这层。知道楼梯存在即可，不用天天爬。

最后一个彩蛋：`#check @List` 会显示 `List : Type u_1 → Type u_1`。那个 `u_1` 说明标准库的 `List` 连"住在第几层"都是参数化的——它在任何一层都能用。这层窗户纸我们先不捅破，知道它不是魔法就行。

# 6.2 类型类：Lean 的接口
%%%
tag := "vol1-ch06-s4"
%%%



上一节的 `applyTwice` 对*所有*类型一视同仁。但生活里更多的是"部分类型才行"的操作：`==` 只能比较"可比较"的类型，`toString` 只能显示"可显示"的类型，`+` 只能加"可加"的类型。这些操作没法对任意 `α` 定义——你怎么"显示"一个你一无所知的 `α`？

换个问法：能不能说"这个函数对任何*会说话的*类型都适用"？类型类（type class）就是 Lean 回答这个问题的方式。

## 6.2.1 `class` / `instance`：以 ToString、BEq、Hashable 为例
%%%
tag := "vol1-ch06-s5"
%%%



用一个具体例子走一遍全流程。假设你有第 4 章那样的 `Point` 结构体，想让它能被 `toString` 打印、被 `==` 比较、被 `hash` 散列。

```lean
structure Point where
  x : Nat
  y : Nat

instance : ToString Point where
  toString p := s!"({p.x}, {p.y})"

#eval toString { x := 1, y := 2 : Point }        -- "(1, 2)"
#eval s!"p = {({ x := 1, y := 2 } : Point)}"     -- "p = (1, 2)"

instance : BEq Point where
  beq p q := p.x == q.x && p.y == q.y

#eval ({ x := 1, y := 2 } : Point) == { x := 1, y := 2 }   -- true
#eval ({ x := 1, y := 2 } : Point) == { x := 3, y := 4 }   -- false

instance : Hashable Point where
  hash p := hash (p.x, p.y)

#eval hash "Lean" == hash "Lean"    -- true（同一个值，同一个散列）
#eval hash "Lean" == hash "Lean4"   -- false
```

机制只有三步，没有魔法：

1. *类型类是一份"能力清单"*。`ToString`、`BEq`、`Hashable` 都是标准库里用 `class` 声明的类，各自规定了一到两个方法签名（`toString`、`beq`、`hash`）。
2. *`instance` 为某个具体类型兑现清单*。上面的三段代码就是三份"兑现"，告诉 Lean：`Point` 会显示、会比较、会散列。
3. *调用时由 Lean 自动查找实例*。你写 `p == q`，Lean 看到 `p : Point`，就去找 `BEq Point` 的实例，找到就用，找不到就报错——这个查找过程叫*实例推断*（instance synthesis）。

如果你熟悉 Java 的接口或 Rust 的 trait，类型类是近亲；但有一个关键差别值得说三遍：*实例可以写在类型定义之外*。`Point` 出生的时候不知道自己会散列，三个月后你照样能给它补一张 `Hashable` 会员卡，不用改 `Point` 一行代码。比喻失效的地方在于：Java 的接口必须由类"声明实现"，而 Lean 的实例是独立登记的全局事实，谁登记都行（通常由类型的作者登记）。

没找到实例会怎样？这正是最值得初学期就混个脸熟的报错：

```
-- 如果删掉上面的 BEq 实例，再比较两个 Point：
-- failed to synthesize instance of type class
--   BEq Point
-- Hint: Adding the command `deriving instance BEq for Point` may allow Lean
-- to derive the missing instance.
```

`failed to synthesize`（合成实例失败）翻译成人话就是："你要的这个能力，这个类型没登记过。"顺带一提，Lean 连补救方案都提示了——这就是下一小节的 `deriving`。

## 完整小例子：自己造一个类型类
%%%
tag := "vol1-ch06-s6"
%%%



光用别人的类不过瘾，我们自己造一个。设计目标：让"会说话"成为一种能力，任何类型只要登记了怎么"说话"，就能被同一个泛型函数播报。

```lean
-- 第一步：声明能力清单
class Speakable (α : Type) where
  speak : α → String

-- 第二步：给若干类型登记实例
instance : Speakable Nat where
  speak n := s!"我是自然数 {n}"

structure Dog where
  name : String

instance : Speakable Dog where
  speak d := s!"{d.name}：汪！"

inductive TrafficLight where
  | red | yellow | green

instance : Speakable TrafficLight where
  speak
    | .red => "红灯，停"
    | .yellow => "黄灯，等一等"
    | .green => "绿灯，行"
```

注意实例的方法体就是一个普通函数，`TrafficLight` 那份甚至直接用了模式匹配。`class` 声明本身不产生任何可执行的东西，它只是立了个规矩：想当 `Speakable`，就得交出 `speak`。

第三步，写一个带*实例约束*的泛型函数。约束写在方括号里：`[Speakable α]` 读作"`α` 可以是任何类型，只要它登记过 `Speakable`"。

```lean
def announce {α : Type} [Speakable α] (x : α) : String :=
  "它说：" ++ Speakable.speak x

#eval announce 42                    -- "它说：我是自然数 42"
#eval announce { name := "旺财" : Dog } -- "它说：旺财：汪！"
#eval announce TrafficLight.green    -- "它说：绿灯，行"

-- 约束可以一直带着走
def chorus {α : Type} [Speakable α] (xs : List α) : List String :=
  xs.map Speakable.speak

#eval chorus [1, 2, 3]                        -- ["我是自然数 1", "我是自然数 2", "我是自然数 3"]
#eval chorus [TrafficLight.red, TrafficLight.green]  -- ["红灯，停", "绿灯，行"]
```

两个细节。其一，类方法的全名带类名前缀：`Speakable.speak`，裸写 `speak` 会报 "unknown identifier"。其二，用 `#check @announce` 看看它的完整签名：

```lean
#check @announce
-- @announce : {α : Type} → [Speakable α] → α → String
```

看到没？`[Speakable α]` 在签名里就是一个参数——实例约束*本质上也是参数*，只是这个参数不由你传，而是由 Lean 的实例推断引擎在调用点自动查表填入。类型类的全部"魔法"，就是这张自动查的表。

## 6.2.2 `deriving`：一行代码换来 Repr / BEq / DecidableEq
%%%
tag := "vol1-ch06-s7"
%%%



给 `Point` 手写 `BEq` 时，我们只是逐字段比较——这种代码毫无创造性。对于"形状规矩"的类型，Lean 可以替你写：

```lean
inductive Firewood where
  | birch | pine | beech
deriving Repr, BEq, DecidableEq, Hashable

#eval Firewood.birch == Firewood.pine       -- false
#eval [Firewood.birch, Firewood.beech]      -- [Firewood.birch, Firewood.beech]
#eval if Firewood.beech = Firewood.beech then "同种柴" else "不同柴"  -- "同种柴"
```

一行 `deriving` 换了四份实例，逐个说：

- `Repr`：让值能被 `#eval` 以 Lean 语法的形式打印出来（就是上面第二行输出里的格式）。
- `BEq`：生成逐构造子、逐字段比较的 `==`。
- `DecidableEq`：让"相等"成为一个可判定的命题，`if` 条件里可以直接写 `=`（第三行），这是写证明时的刚需。
- `Hashable`：让值能进散列表。

结构体同样可以派生：

```lean
structure Player where
  name : String
  score : Nat
deriving Repr, BEq

#eval { name := "ann", score := 3 : Player } == { name := "ann", score := 3 }  -- true
```

派生的前提是"每个组成部件都已经会"：派生 `Player` 的 `BEq` 之所以成功，是因为 `String` 和 `Nat` 各自有 `BEq` 实例。如果你的结构体里塞了个函数字段，派生就会失败——函数没有通用的比较方式。另外记住上一小节那条报错提示：忘了 `deriving` 时，Lean 常会主动提醒你可以补上。

顺带分清一对容易混淆的类：`Repr` 和 `ToString` 都能"打印"，但服务对象不同。`Repr` 是给程序员看的，输出尽量是*能粘回编辑器重新求值的 Lean 语法*（`{ x := 1, y := 2 }` 这种）；`ToString` 是给最终用户看的，怎么好看怎么来（`"(1, 2)"`）。`#eval` 优先用 `Repr`；`s!"{x}"` 插值用的是 `ToString`。调试时派生 `Repr`，给用户提供输出时手写 `ToString`，各司其职。

# 6.3 常用抽象速览
%%%
tag := "vol1-ch06-s8"
%%%



## 6.3.1 Inhabited / Append / HAdd：一张常用类的地图
%%%
tag := "vol1-ch06-s9"
%%%



标准库预置了一批小类型类，每个只表达一个最小能力。挑三个最常用的上手，其余的查表即可。

`Inhabited` 回答"这个类型有没有一个默认的占位值"。它的方法叫 `default`：

```lean
#eval (default : Nat)          -- 0
#eval (default : List String)  -- []
#eval (default : Bool)         -- false

-- 空列表取头元素时不报错，退回默认值
def headOrDefault {α : Type} [Inhabited α] (xs : List α) : α :=
  match xs with
  | [] => default
  | x :: _ => x

#eval headOrDefault ([] : List Nat)   -- 0（空列表，退回默认值）
#eval headOrDefault ["a", "b"]        -- "a"
```

约束可以叠加。下面这个求和函数要求 `α` "可加"且"有零"：

```lean
def sumOf {α : Type} [Add α] [Zero α] (xs : List α) : α :=
  match xs with
  | [] => 0
  | x :: rest => x + sumOf rest

#eval sumOf [1, 2, 3, 4]      -- 10
#eval sumOf ([] : List Nat)   -- 0
```

而 `++` 背后的是 `Append`/`HAppend`，对列表和字符串各有各的实例：

```lean
#eval [1, 2] ++ [3, 4]          -- [1, 2, 3, 4]
#eval "hello " ++ "world"       -- "hello world"
```

常用类一览（只列本书会用到的）：

:::table +header
*
  * 类型类
  * 提供的操作
  * 含义
  * 典型实例
*
  * `ToString α`
  * `toString`
  * 转成字符串
  * `Nat`、`String`、你自己登记的类型
*
  * `Repr α`
  * `repr`
  * 以 Lean 语法打印
  * 几乎所有可派生的数据类型
*
  * `BEq α`
  * `==`
  * 布尔相等
  * `Nat`、`String`、`List α`（若 `α` 有）
*
  * `DecidableEq α`
  * 判定 `a = b`
  * 让 `=` 能进 `if`
  * 同上
*
  * `Hashable α`
  * `hash`
  * 计算散列值
  * `Nat`、`String`
*
  * `Inhabited α`
  * `default`
  * 提供默认占位值
  * `Nat`（0）、`List α`（`[]`）、`Bool`（false）
*
  * `Add α` / `HAdd α β γ`
  * `+`
  * 加法（`HAdd` 允许左右类型不同）
  * `Nat`、`Int`、`Float`
*
  * `Append α` / `HAppend α β γ`
  * `++`
  * 拼接
  * `List α`、`String`
*
  * `OfNat α n`
  * 数字字面量
  * 让 `42` 可以当 `α` 用
  * 各种数值类型
*
  * `Zero α` / `Neg α` 等
  * `0`、`-x`
  * 代数零件
  * 数值类型
:::

看到这张表，你可能会觉得类型类已经到了抽象的尽头。还没有。注意表里每一行都是给*一个类型* `α` 登记能力。而 `List`、`Option` 这类"还差一个参数才是类型"的家伙（类型是 `Type → Type`），也有三个极强的类可以登记：`Functor`、`Applicative`、`Monad`——学会了它们，`do` 记法、错误处理、IO 全都迎刃而解。它们值得单独一章，也就是下一章。

# 动手试试
%%%
tag := "vol1-ch06-s10"
%%%



1. *模仿*：写 `swap {α β : Type} (p : α × β) : β × α`，交换一个有序对的两个分量。用 `swap ("age", 30)` 验证。提示：结果的第一分量是 `p.2`。
2. *模仿升级*：仿照 `compose` 写 `compose3`，把三个函数 `h`、`g`、`f` 串成 `h (g (f x))`。想想需要几个类型参数。
3. *创造*：给 `Bool` 写一个 `Speakable` 实例（`true` 说"真"，`false` 说"假"），然后用 `announce true` 测试。进阶挑战：给 `List α` 写实例——注意实例本身也可以带约束，写成 `instance [Speakable α] : Speakable (List α)`，让每个元素自己开口。
4. *破坏式练习*：把这段敲进编辑器并逐条解读报错：
```
   #eval announce (3.14 : Float)
   -- failed to synthesize instance of type class Speakable Float
   
```
   再试 `#eval applyTwice (· + 1)`（故意少给一个参数），会得到 `could not synthesize a Repr or ToString instance for type Nat → Nat`。为什么 `#eval` 一个"还没喂饱的函数"必然失败？把结果绑定成 `def doubleNat : Nat → Nat := applyTwice (· + 1)` 再 `#eval doubleNat 5`，错误消失了吗？
5. *宇宙探索*：依次 `#check Type 3`、`#check (Type → Type)`，预测每一行的输出再核对。`Type → Type` 住在哪一层？为什么不是第 0 层？

# 参考解答
%%%
tag := "vol1-ch06-s11"
%%%



```lean
-- 练习 1
def swap {α β : Type} (p : α × β) : β × α := (p.2, p.1)

#eval swap ("age", 30)        -- (30, "age")
#eval swap (swap (true, "x")) -- (true, "x")（换两次回到原样）

-- 练习 2：四个类型参数，一路接力
def compose3 {α β γ δ : Type} (h : γ → δ) (g : β → γ) (f : α → β) (x : α) : δ :=
  h (g (f x))

#eval compose3 String.length (· ++ "!") (· ++ "hi") "say"  -- 6

-- 练习 3
instance : Speakable Bool where
  speak b := if b then "真" else "假"

instance [Speakable α] : Speakable (List α) where
  speak xs := "[" ++ ", ".intercalate (xs.map Speakable.speak) ++ "]"

#eval announce true            -- "它说：真"
#eval announce [1, 2, 3]       -- "它说：[我是自然数 1, 我是自然数 2, 我是自然数 3]"
#eval announce [[1], [2, 3]]   -- "它说：[[我是自然数 1], [我是自然数 2, 我是自然数 3]]"
-- 最后这行能工作，是因为 List (List Nat) 的实例
-- 用了 List Nat 的实例——实例推断是可以递归的。

-- 练习 4
-- 报错一：Float 没有登记 Speakable 实例，
-- "failed to synthesize" 就是"查表没查到"。
-- 报错二：#eval 需要把结果显示出来，而函数没有 Repr/ToString 实例，
-- 不是 applyTwice 错了，是"打印函数"这件事本身不合法。
def doubleNat : Nat → Nat := applyTwice (· + 1)
#eval doubleNat 5   -- 7

-- 练习 5
#check Type 3         -- Type 3 : Type 4
#check (Type → Type)  -- Type → Type : Type 1
-- 规则简版：函数类型的层级由定义域和值域决定。
-- 这里的定义域 Type 自己就是 Type 1 的居民，
-- 所以由它组成的函数类型也归 Type 1 管。
```


# 本章小结
%%%
tag := "vol1-ch06-s12"
%%%



- `{α : Type}` 把类型变成参数，一份代码服务所有类型；花括号让 Lean 自动推断，`f (α := Int)` 可按名显式给。
- 多态函数对类型参数一无所知，这既是限制也是保证：签名越通用，行为越可预测。
- 宇宙分层的唯一目的：禁止 `Type : Type` 式的自指，保住逻辑一致性；日常只需记得 `Type : Type 1`。
- 类型类 = 能力清单（`class`）+ 逐类型兑现（`instance`）+ 自动查表（实例推断）；实例约束 `[C α]` 写在方括号里。
- `deriving` 一行派生 `Repr`、`BEq`、`DecidableEq`、`Hashable` 等机械实例；报错 `failed to synthesize` 的意思永远是"这个能力没登记"。

# 下一站
%%%
tag := "vol1-ch06-s13"
%%%



第 7 章我们把类型类用到更猛的对象上：`Functor`、`Applicative`、`Monad`——给 `Type → Type` 登记能力的三张王牌，`>>=` 和 `do` 记法的真身都在那里。如果你想先缓缓，可以回第 5 章把递归和终止性再巩固一遍；第 7 章的代码密度会上一个台阶。

```lean
end ChVol1Ch06
```
