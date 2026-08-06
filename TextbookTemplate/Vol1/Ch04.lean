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

#doc (Manual) "第4章 结构体与归纳类型：给数据建模" =>

%%%
tag := "ch-04"
file := "ch-04"
%%%

```lean
namespace ChVol1Ch04
```

你接了朋友一个小活：给他的桌游店写个积分系统。玩家信息你图省事，用元组存——`("张三", 100, true)`，分别表示名字、积分，以及……第三个 `Bool` 是什么来着？是"是否会员"还是"是否已付款"？一周后你自己都答不上来。

问题不在记性，而在数据没有*结构*：三个值被塞进一个没有名字的容器里，意义全靠口头约定。本章要解决的正是这个问题：在 Lean 里怎样给数据建模——什么时候把几个值"打包"在一起（结构体），什么时候表达"几种情况之一"（归纳类型），以及，为什么说好的建模能让一大类 bug 在编译期就不可能存在。

> *本章地图*
> - *前置章节*：第 3 章（值、函数与类型）。如果你跳过了它，只需要知道：`#eval` 就地求值、`#check` 查看类型、`def 名字 : 类型 := 值` 用来定义东西。
> - *你将学到*：用结构体（structure）打包有名字的字段，包括构造、取值、更新和继承；用归纳类型（inductive）表达"若干种情况之一"，从枚举一路写到树；发现 `Option` 和 `List` 其实没有任何魔法；最后亲手为一个表达式计算器设计数据类型——它是下一章的主角。
> - *预计阅读时间*：约 45 分钟。

# 4.1 structure：有名字的元组
%%%
tag := "vol1-ch04-s1"
%%%



## 4.1.1 定义与构造
%%%
tag := "vol1-ch04-s2"
%%%



几乎所有语言都有"记录"这种东西：C 的 `struct`、Python 的 dataclass、JavaScript 的对象字面量。Lean 的版本叫*结构体*（structure）。一句话说透：*结构体就是字段有名字的元组*。元组靠位置记，结构体靠名字记——`x` 就是 `x`，不存在"第三个字段是啥"的问题。

```lean
structure Point where
  x : Float
  y : Float

def origin : Point := { x := 0.0, y := 0.0 }

#eval origin.x    -- 0.000000
```

逐行看：`structure Point where` 定义了一个*全新的类型* `Point`，它有两个字段；`{ x := 0.0, y := 0.0 }` 是结构体字面量，用这个语法构造一个值；`origin.x` 是点记法，取出字段。这些和其他语言里的记录没什么两样。

但有一个坑，几乎每个初学者都会踩：`{ ... }` 记法要求 Lean 已经知道目标类型。把光标放到 `#check` 上试试：

```
#check { x := 0.0, y := 0.0 }
-- invalid {...} notation, expected type is not known
```

为什么不肯猜？因为不同的结构体允许有同名字段——`Point` 有 `x`、`y`，你再定义一个三维点类型 `Point3D`，它也可以有 `x`、`y`、`z`。光看 `{ x := 0.0, y := 0.0 }`，Lean 不知道你想要哪一个。给它一个类型标注就行：

```lean
#check ({ x := 0.0, y := 0.0 } : Point)    -- { x := 0.0, y := 0.0 } : Point
```

在 `def origin : Point := ...` 里不需要标注，因为冒号后面的 `Point` 已经把类型告诉了编译器——标注只在"上下文推不出来"时才需要。

顺带揭开一个幕布：定义 `structure` 时，Lean 悄悄生成了构造子 `Point.mk` 和字段访问函数 `Point.x`、`Point.y`。你写的 `origin.x` 本质上是 `Point.x origin` 的语法糖。点记法的能力远不止取字段——`xs.map f`、`rest.foldl max x` 这类"值点函数"的写法都是它的泛化形态，后面各章会反复用到。

结构体生活在函数式世界里，所以遵守函数式的规矩：*不能原地修改*。想"把 x 坐标清零"，做法是造一个新值，把要改的字段换掉、其余照抄：

```lean
-- { p with x := 0 } 的意思是：以 p 为底，只把 x 换成 0
def zeroX (p : Point) : Point :=
  { p with x := 0 }

def fourAndThree : Point := { x := 4.3, y := 3.4 }

#eval zeroX fourAndThree    -- { x := 0.000000, y := 3.400000 }
#eval fourAndThree          -- { x := 4.300000, y := 3.400000 }（原值纹丝不动）
```

第二次 `#eval` 是关键证据：`fourAndThree` 没有被修改。"更新"得到的是一个新值，旧值安然无恙。如果你来自 Java 或 Python，这个习惯要花几天适应；但它换来的是：把任何一个值交给别的函数时，你永远不用担心它被偷偷改掉。

## 4.1.2 继承与组合
%%%
tag := "vol1-ch04-s3"
%%%



结构体的字段可以是任何类型，包括另一个结构体。表达"矩形"最自然的方式就是两个点：

```lean
structure Rectangle where
  topLeft : Point
  bottomRight : Point

def unitSquare : Rectangle :=
  { topLeft := { x := 0.0, y := 1.0 }
    bottomRight := { x := 1.0, y := 0.0 } }

#eval unitSquare.bottomRight.x    -- 1.000000
```

注意嵌套的字面量：内层的 `{ x := 0.0, y := 1.0 }` 不需要标注类型，因为字段 `topLeft : Point` 的声明已经提供了目标类型——这就是 4.1.1 那条规则的又一次应用。

如果几个结构体共享一批字段，Lean 还支持 `extends` 继承：

```lean
structure MythicalCreature where
  large : Bool
deriving Repr

structure Monster extends MythicalCreature where
  vulnerability : String
deriving Repr

def troll : Monster where
  large := true
  vulnerability := "sunlight"

#eval troll.large                 -- true（父结构的字段直接用）
#eval troll.toMythicalCreature    -- { large := true }
```

`deriving Repr` 先混个脸熟：它让 Lean 自动生成"把这个类型的值打印成字符串"的方法，这样 `#eval` 才知道怎么显示结果。第 6 章讲类型类时会把它彻底讲透。

这里有个诚实的提醒：Lean 的 `extends` 和面向对象的继承只是长得像。它没有方法表、没有虚函数，幕后就是*组合*——编译器在 `Monster` 里塞了一个 `MythicalCreature` 类型的字段，再帮你生成 `toMythicalCreature` 这样的转换函数和字段转发。把它当"带语法糖的组合"来理解，你就不会对它抱有多态之类的错误期待。

# 4.2 inductive：数据是一棵有限深度的树
%%%
tag := "vol1-ch04-s4"
%%%



换个问题。桌游店每周固定休息一天，怎么表示"星期几"？用 `String` 存 `"monday"`？拼成 `"mondey"` 编译器眼皮都不抬。用 `Nat` 存 `0` 到 `6`？谁能忍住不写 `7`。你真正想说的是：*星期只有七种，多一种少一种都是错的*。这种"把可能性一枚一枚数出来"的类型，就是*归纳类型*（inductive）。

## 4.2.1 从枚举到带数据的构造子
%%%
tag := "vol1-ch04-s5"
%%%



最简单的归纳类型就是枚举：

```lean
inductive Weekday where
  | monday | tuesday | wednesday | thursday | friday | saturday | sunday
deriving Repr

#eval Weekday.friday    -- Weekday.friday
```

`monday`、`tuesday` 这些叫*构造子*（constructor）——它们是造出 `Weekday` 类型值的全部合法方法。删掉 `deriving Repr` 试试，`#eval` 会抱怨不知道怎么显示这个类型的值（错误信息里会出现 `Repr`）；加上它，一切如常。

光枚举还不够。回到建模现场：图纸上的零件形状，要么是一个圆（一个半径），要么是一个矩形（两条边长）。"二选一"之外，每种选择还*携带着自己的数据*：

```lean
inductive Shape where
  | circle : Float → Shape
  | rect : Float → Float → Shape
deriving Repr

def coin : Shape := Shape.circle 0.5
def card : Shape := Shape.rect 8.5 5.4

#eval coin    -- Shape.circle 0.500000
#eval card    -- Shape.rect 8.500000 5.400000
```

读法：`circle : Float → Shape` 表示"给我一个 `Float`，我还你一个 `Shape`"。构造子就是函数——准确说，是只负责打包、绝不变身的函数。顺带两个术语：这种"几种情况取其一"的类型叫*和类型*（sum type）；4.1 的结构体那种"字段全都要"的类型叫*积类型*（product type）。名字来自集合大小的乘法与加法，现在记不住无所谓。

最后一块拼图：构造子还可以引用正在定义的类型自身。于是一棵任意大小的二叉树只需要两行：

```lean
inductive Tree where
  | leaf : Tree
  | node : Nat → Tree → Tree → Tree
deriving Repr

def tinyTree : Tree :=
  Tree.node 3 (Tree.node 1 Tree.leaf Tree.leaf) Tree.leaf

#eval tinyTree
-- Tree.node 3 (Tree.node 1 (Tree.leaf) (Tree.leaf)) (Tree.leaf)
```

`node` 携带一个 `Nat` 和*两棵更小的树*。这里藏着一个贯穿全书的核心图景，值得说慢一点：*每个归纳类型的值，都是一棵有限深度的树*——构造子是节点，构造子携带的数据是子树，不携带数据的构造子（`leaf`、`monday`）是叶子。因为每一步构造都必须落在某个具体的值上，你写不出无限深的"树"。这个比喻在哪里会失效？构造子其实还能携带函数（那样就能描述无限流之类的"潜在无穷"），但那是后话，本章的数据都是老实树。

## 4.2.2 Option 和 List 其实都是 inductive
%%%
tag := "vol1-ch04-s6"
%%%



现在揭晓一个可能让你重新理解这门语言的事实：第 3 章用过的 `Option`（`some` / `none`）、`List`（`[]` / `::`），甚至 `Bool` 和 `Nat`，全都是归纳类型，定义方式和我们的 `Weekday` 毫无区别。让 Lean 自己作证：

```lean
#print Option
-- inductive Option.{u} : Type u → Type u
-- number of parameters: 1
-- constructors:
-- Option.none : {α : Type u} → Option α
-- Option.some : {α : Type u} → α → Option α
```

`Option` 就是一个带两个构造子的归纳类型：`none` 什么都不带，`some` 带一个值。所谓"可空"，没有任何编译器特批的魔法，就是一个普通数据类型。`{α : Type u}` 花括号的含义（类型参数与隐式参数）是第 6 章的内容，现在只需看个大意。

眼见为实，我们亲手复刻一份。但直接写 `inductive Option where ...` 会吃到一记报错：

```
`Option` has already been declared
```

道理很简单：标准库已经定义过 `Option`，Lean 不允许同名覆盖——否则你文件里的每个 `some` 都会变得语义不明。解决办法是包进 `namespace`，给新定义一个独立的全名：

```lean
namespace MyPlayground

inductive MyOption (α : Type) where
  | none : MyOption α
  | some : α → MyOption α
deriving Repr

inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α
deriving Repr

end MyPlayground

open MyPlayground in
#eval MyOption.some 42    -- MyPlayground.MyOption.some 42
```

`namespace ... end` 之间的定义，全名都带前缀：`MyPlayground.MyOption` 与标准库的 `Option` 井水不犯河水。看一眼 `#eval` 的输出，它打印的正是全名。

既然 `Option`、`List` 都是普通归纳类型，那么"拆开用"它们的手段自然也是通用的——比如判断 `head?` 返回的是 `some` 还是 `none`。这个手段叫*模式匹配*，是下一章的主菜，本章你只需要先建立"构造子是数据的形状"这个直觉。

# 4.3 建模实战：给表达式计算器建模
%%%
tag := "vol1-ch04-s7"
%%%



## 4.3.1 从错误示范到表达式树
%%%
tag := "vol1-ch04-s8"
%%%



把本章学到的东西合起来，做一件有成就感的事：为一个能算 `1 + 2 * 3` 的表达式计算器设计数据类型。这个类型在下一章会被配上求值函数，所以值得我们认真设计一遍。

先故意走错路。最直觉的方案是用字符串：表达式就是 `"1 + 2 * 3"` 这样的 `String`。这个方案有三个没法洗的毛病：

1. *垃圾合法*：`"1 + +"`、`"呵呵哒"` 都是合法的 `String`，类型系统完全不拦着；
2. *处处解析*：每次使用之前都要重新切字符串、认数字，错误处理散落一地；
3. *知识错位*：乘法优先于加法这件事，被埋在"字符串该怎么读"的约定里，而不是写在数据本身。

好的建模有一条黄金法则：*让非法状态无法表示*（make illegal states unrepresentable）。我们换自然语言把需求说一遍：*一个表达式，要么是一个数字，要么是两个表达式相加、相减或相乘。*这句话几乎可以直接翻译成 Lean——"要么……要么……"就是归纳类型，"携带两个表达式"就是递归构造子：

```lean
inductive Expr where
  | num : Nat → Expr
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | times : Expr → Expr → Expr
  deriving Repr
```

四个构造子，一个不多一个不少：`num` 把数字打包成表达式；`plus`、`minus`、`times` 各拿两个子表达式拼出更大的表达式。试试看 `1 + 2 * 3` 长什么样：

```lean
def onePlusTwoTimesThree : Expr :=
  Expr.plus (Expr.num 1) (Expr.times (Expr.num 2) (Expr.num 3))

#eval onePlusTwoTimesThree
-- Expr.plus (Expr.num 1) (Expr.times (Expr.num 2) (Expr.num 3))
```

注意一个漂亮的副产品：树的形状直接编码了运算优先级——`times` 整棵嵌在 `plus` 的下面，"先乘后加"是结构的天然结果，不需要括号规则，也不存在 `"1 + +"` 的生存空间。这就是 4.2 说的"有限深度的树"的一次实战：每个表达式都是有限次构造拼出来的。

复盘一下这次设计里的三个决策，以后你给自己的问题建模时会反复用到同样的思路：

- *为什么每个运算符单独一个构造子*，而不是 `op : String → Expr → Expr → Expr` 用一个字符串表示运算符？因为那样 `"加减乘"` 之外的垃圾运算符又能溜进来——字符串方案的毛病换了个马甲回来。四种运算符就是四种，枚举它们。
- *为什么 `num` 用 `Nat` 而不是 `Int` 或 `Float`*？为了把前一章的复杂度挡在门外（`Int` 的负数、`Float` 的近似都会引入额外的话题）。代价是减法会有点"惊喜"——回忆第 3 章，`Nat` 的减法向下截断为 0，所以 `1 - 2` 会算出 `0`。下一章求值时我们会亲眼看到这个结果。
- *为什么让构造子递归*，而不是搞一个"运算符 + 操作数列表"的扁平结构？因为表达式的本质就是嵌套，树的类型配树的数据，不多不少。

现在它只是一棵安静的树，还不会算数。下一章我们给它写 `eval` 函数，让 `#eval` 真的算出 `7`。

# 动手试试
%%%
tag := "vol1-ch04-s9"
%%%



*练习 1（模仿）*：定义一个 `Book` 结构体，含字段 `title : String`、`author : String`、`pages : Nat`。构造一本你喜欢的书，`#eval` 出它的作者；再用 `{ ... with ... }` 造一个"加厚 200 页"的新版本，并确认原书没变。

*练习 2（破坏式）*：新建一个文件，原样写下 `inductive Option where | none | some`（不带 `namespace`），读一读报错信息，注意它说的是"已经声明过"而不是"语法错误"。然后用 `namespace` 修好它，并 `#eval` 一个值来确认全名变了。

*练习 3（模仿）*：定义 `inductive TrafficLight`，含 `red`、`yellow`、`green` 三个构造子，`deriving Repr`，然后 `#eval` 一个 `[TrafficLight.red, TrafficLight.green]` 列表。

*练习 4（创造）*：给 `Shape` 增加一个 `triangle` 构造子，携带三条边长（三个 `Float`），构造一个 `3-4-5` 的三角形并 `#eval`。

*练习 5（建模思考）*：为学生成绩建模。要求：学生有姓名和学号；成绩要么是具体分数（0–100 的 `Nat`），要么是"缺考"；"缺考的学生带着分数"这种状态必须无法表示。先想清楚该用结构体、归纳类型，还是两者组合，再动手写。

*提示*：练习 5 里"要么……要么……"是归纳类型的信号，"既有……又有……"是结构体的信号。

## 参考解答
%%%
tag := "vol1-ch04-s10"
%%%



```lean
-- 练习 1
structure Book where
  title : String
  author : String
  pages : Nat
deriving Repr

def favorite : Book := { title := "Lean 漫游指南", author := "佚名", pages := 300 }

#eval favorite.author                          -- "佚名"
#eval { favorite with pages := 500 }           -- { title := "Lean 漫游指南", author := "佚名", pages := 500 }
#eval favorite                                 -- pages 仍是 300，原值不变

-- 练习 2
namespace MyPlayground2

inductive MyOption2 where
  | none : MyOption2
  | some : Nat → MyOption2
deriving Repr

end MyPlayground2

#eval MyPlayground2.MyOption2.some 7           -- MyPlayground2.MyOption2.some 7

-- 练习 3
inductive TrafficLight where
  | red | yellow | green
deriving Repr

#eval [TrafficLight.red, TrafficLight.green]   -- [TrafficLight.red, TrafficLight.green]

-- 练习 4
inductive Shape2 where
  | circle : Float → Shape2
  | rect : Float → Float → Shape2
  | triangle : Float → Float → Float → Shape2
deriving Repr

#eval Shape2.triangle 3.0 4.0 5.0              -- Shape2.triangle 3.000000 4.000000 5.000000

-- 练习 5：成绩"二选一"用归纳类型，学生"既有姓名又有成绩"用结构体
inductive Grade where
  | score : Nat → Grade
  | absent : Grade
deriving Repr

structure Student where
  name : String
  id : Nat
  grade : Grade
deriving Repr

#eval { name := "李雷", id := 1, grade := Grade.score 92 : Student }
-- { name := "李雷", id := 1, grade := Grade.score 92 }
#eval { name := "韩梅梅", id := 2, grade := Grade.absent : Student }
-- { name := "韩梅梅", id := 2, grade := Grade.absent }
```

练习 5 的关键取舍：如果把成绩设计成 `score : Nat` 外加一个 `isAbsent : Bool`，那么 `isAbsent := true` 且 `score := 92` 这种自相矛盾的值也能造出来——又掉回本章开头元组的坑。把"缺考"和"带分数"做成归纳类型的两个互斥构造子，矛盾状态在类型层面就不存在。

# 本章小结
%%%
tag := "vol1-ch04-s11"
%%%



- *结构体是有名字的元组*：`{ 字段 := 值, ... }` 构造，点记法取值，`{ p with x := 0 }` 函数式更新——造新值，不动旧值。
- 结构体字面量需要已知的目标类型；上下文推不出来时，用 `( ... : Point)` 标注。
- `extends` 继承字段，但幕后是组合加语法糖，别用面向对象的直觉期待它。
- *归纳类型表达"若干种情况之一"*：构造子可以枚举、可以携带数据、可以递归引用自身；每个值都是一棵有限深度的树。
- `Option`、`List`、`Bool`、`Nat` 都是普通归纳类型，没有魔法；亲手复刻标准库定义时记得包 `namespace`，避免 "has already been declared"。

# 下一站
%%%
tag := "vol1-ch04-s12"
%%%



下一章给本章的 `Expr` 配上 `eval` 函数，让表达式树真正算出值来——为此你要学会函数式编程的心跳：模式匹配与递归，还会第一次见到 Lean 的终止性检查。心里惦记着证明的读者请耐心：第 9 章之前的这段函数式功底，一章都省不掉。

```lean
end ChVol1Ch04
```
