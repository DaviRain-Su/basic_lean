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

#doc (Manual) "第3章 值、函数与类型：函数式编程的地基" =>

%%%
tag := "ch-03"
file := "ch-03"
%%%

```lean
namespace ChVol1Ch03
```

> *本章地图*
> - *前置章节*：第 2 章（装好环境、会用 `#eval`）。如果你跳过了它，只需要知道一件事：在 VS Code 里新建一个 `.lean` 文件，写下 `#eval 1 + 2`，把光标挪到这一行，就能在 Infoview 里看到结果 `3`。
> - *你将学到*：Lean 世界里只有表达式没有语句；`Nat`、`String`、`Bool`、`Float`、`Char` 五位原生居民各有什么脾气；为什么 `0.6 - 0.4` 显示 `0.200000` 却不等于 `0.2`；怎么定义函数、写匿名函数、玩部分应用；以及 `List`、`Option`、`Prod`、`Sum` 四个天天要打交道的容器。
> - *预计阅读时间*：约 40 分钟（含练习）。

# 3.1 一切皆表达式
%%%
tag := "vol1-ch03-s1"
%%%



先看一个"没有"的东西：Lean 里没有语句（statement）。

在 C、Java、Python 里，程序是一串"做这件事、再做那件事"的命令；`if` 是控制流，`x = 5` 是赋值。Lean 完全不是这个路数——它更像一张巨大的口算题：你写下的每个式子都会*算出一个值*，程序的意义就是把大表达式一步步替换成它的值。`if 1 > 2 then "yes" else "no"` 不是"根据条件执行分支"，而是一个值就是 `"no"` 的表达式，可以塞进任何需要字符串的地方：

```lean
#eval String.append "it is " (if 1 > 2 then "yes" else "no")
-- "it is no"
```

把 `if` 直接嵌进函数调用的参数里，这在很多命令式语言里是语法错误。在 Lean 里它天经地义，因为 `if` 是表达式，表达式该出现在哪它就能出现在哪。这个心智模型——*一切皆表达式，求值即替换*——会贯穿全书：后面写递归、写证明，本质上都是在构造会被"替换到底"的式子。

## 3.1.1 值与类型：Nat、String、Bool、Float、Char 五大原生居民
%%%
tag := "vol1-ch03-s2"
%%%



既然一切都要算出值，第一个问题自然是：值都长什么样？先认识五位出场率最高的原生居民：

```lean
#eval 42        -- 42      （Nat：自然数，任意精度，不会是负的）
#eval "hello"   -- "hello" （String：字符串）
#eval true      -- true    （Bool：布尔值，只有 true 和 false）
#eval 'a'       -- 'a'     （Char：单个字符，注意是单引号）
#eval 3.14      -- 3.140000（Float：双精度浮点数）
```

每个值都归属于一个*类型*（type）。类型就是值的"物种标签"：`42` 是 `Nat`，`"hello"` 是 `String`。想查标签，用 `#check`——它只看类型不求值，和 `#eval` 正好互补：

```lean
#check 42       -- 42 : Nat
#check "hello"  -- "hello" : String
#check 1.2      -- 1.2 : Float
```

冒号读作"是……类型的"。`42 : Nat` 就是"42 是个 Nat"。

这几个类型里有两个的脾气和直觉不太合拍，现在就得说清楚。第一个是 `Nat`：它是*无符号*的，没有负数。那 `1 - 2` 怎么办？Lean 的选择是"截断到 0"，也叫饱和减法：

```lean
#eval (1 - 2 : Nat)   -- 0   （Nat 不能为负，结果截断为 0）
#eval (1 - 2 : Int)   -- -1  （换成 Int 才是数学上的答案）
```

这对习惯了"自动变成 -1"的程序员是个暗坑：写 `(n - 1)` 时如果 `n` 恰好是 `0`，得到的不是报错也不是 `-1`，而是悄无声息的 `0`，后面的逻辑可能错得毫无声息。规则很简单：*可能减出负数的场合，用 `Int`；确定不会负、或者就想要"到 0 为止"的语义，才用 `Nat`*。顺带一提，写成 `(1 - 2 : Nat)` 这种括号加冒号的形式，是在显式告诉 Lean"这个表达式按 Nat 来算"——数字字面量默认就是 `Nat`，这里写出来是为了对比。

第二个脾气古怪的居民是 `Float`，它的戏份值得单独一小节。

## 3.1.2 一个有趣的现象：`0.6 - 0.4` 等于 `0.2` 吗？
%%%
tag := "vol1-ch03-s3"
%%%



口算一下，当然等于。那我们问问 Lean：

```lean
#eval 0.6 - 0.4          -- 0.200000
#eval 0.6 - 0.4 == 0.2   -- false
```

第一行显示 `0.200000`，第二行却斩钉截铁地说 `false`。显示出来明明相等，一比就不等——这不是 Lean 出 bug 了，而是两件事叠在一起的"障眼法"。

*第一层：`Float` 本来就不精确。* Lean 的 `Float` 是 IEEE 754 双精度浮点数，等价于 C 的 `double`、Python 的 `float`。十进制的 `0.6`、`0.4`、`0.2` 在二进制浮点里全都无法精确表示；`0.6 - 0.4` 的真实值大约是 `0.19999999999999996`，和字面量 `0.2` 不是同一个比特模式，`==` 比较比特模式，自然是 `false`。这一点和 Python、JavaScript 完全一致，不是 Lean 的特例。

*第二层：显示在"撒谎"。* 既然真实值是 `0.19999999999999996`，为什么 `#eval` 打印出 `0.200000`？因为 Lean 打印 `Float` 时，`Float.toString` 只保留 6 位小数，多余的部分被四舍五入藏起来了。*你看到的 `0.200000` 是一件熨平褶皱的衬衫，不是身材本身。* 所以永远不要用"#eval 显示相等"来判断两个浮点数相等——想判断，用 `==`，或者直接别用 `Float`。

还有个细节顺带说破：Lean 里其实没有专门的"浮点字面量"。`0.6` 是通过一个叫 `OfScientific` 的类型类展开成科学计数法表示（大致是"6 乘以 10 的 -1 次方"）再求值的，结果仍是二进制浮点数，不会偷偷变成精确小数。类型类我们第 6 章才正式讲，这里只需记住：*`0.6` 不是有理数，它从诞生的那一刻起就是近似的*。

那需要精确计算怎么办？用 `Rat`——Lean 核心库提供的有理数，分子分母精确存储：

```lean
#eval ((6/10 : Rat) - 4/10 == 2/10)   -- true（精确有理数运算）
```

这次是真相等了。经验法则一句话：*算钱、算比例、要证明性质，用 `Rat`；算物理模拟、图形学、只关心大概其的值，才用 `Float`。*

# 3.2 函数是第一公民
%%%
tag := "vol1-ch03-s4"
%%%



"第一公民"（first-class citizen）是个被用滥的词，落到实处的意思就三条：函数可以绑给名字、可以作为参数传给别的函数、可以作为返回值从函数里出来。Lean 三条全占，而且占得理直气壮——因为函数和其他值一样，都是表达式算出来的值。

## 3.2.1 def 定义、lambda 与柯里化
%%%
tag := "vol1-ch03-s5"
%%%



定义用 `def`：

```lean
def hello := "Hello"              -- 类型自动推断为 String
def leanStr : String := "Lean"      -- 也可以显式标注

#eval String.append hello (String.append " " leanStr)
-- "Hello Lean"
```

注意 `:=` 这个符号。它读作"定义为"：`hello := "Hello"` 是说 `hello` 这个名字*从此就是* `"Hello"`，不是给变量赋值。Lean 里没有重新赋值这回事——名字一旦绑定，终身不变。这听起来束手束脚，实际是巨大的自由：你读到任何一处 `hello`，都不需要追问"它现在被改成什么了"，它永远是你第一次见到它时的样子。

定义函数和定义字符串用的是同一个 `def`，参数写在名字后面：

```lean
def add1 (n : Nat) : Nat := n + 1

#eval add1 7    -- 8
```

函数应用不用括号，参数之间用空格：`add1 7`，而不是 `add1(7)`。只有嵌套调用时才需要括号分组，比如 `add1 (add1 7)`。

现在看多参数函数，这里藏着函数式编程最经典的一个小魔术：

```lean
def maximum (n : Nat) (k : Nat) : Nat :=
  if n < k then k else n

#check (maximum)    -- maximum : Nat → Nat → Nat
#check maximum 3    -- maximum 3 : Nat → Nat
```

`maximum` 的类型是 `Nat → Nat → Nat`。箭头是*右结合*的，这行类型读作 `Nat → (Nat → Nat)`："收一个 Nat，返回一个'收 Nat 返回 Nat 的函数'"。所以 `maximum 3` 不是"参数没给够的半成品错误"，而是一个货真价实的新函数——"和 3 比大小"。再喂给它一个参数才得到最终答案：

```lean
#eval maximum 3 10      -- 10
#eval (maximum 3) 10    -- 10（和上一行是同一件事）
```

这个"多参数函数 = 逐次返回函数的一元函数"的把戏叫*柯里化*（currying）。只给一部分参数得到新函数，叫*部分应用*（partial application）。它不只是理论玩具：柯里化让你能把"配置"和"数据"分开喂——先喂配置得到一个定制好的函数，再把函数传遍全程序。

不想给一次性的小函数起名字？用 lambda，写作 `fun x => ...`：

```lean
#eval (fun x => x + 1) 7    -- 8
```

`fun x => x + 1` 就是一个匿名函数：参数 `x`，函数体 `x + 1`。它最常见的去处是作为参数传给*高阶函数*（收函数当参数的函数）：

```lean
def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

#eval twice (fun x => x + 2) 10   -- 14（10 被加了两次 2）
#eval twice (maximum 3) 10        -- 10（先 max 3 得 10，再 max 3 仍得 10）
```

第二行把 `fun x => x + 2` 递了进去；第三行更妙——`maximum 3` 是刚才部分应用得到的函数，也被递了进去。函数作为值传来传去，就这么自然。

## 3.2.2 类型标注、类型推断与 #check
%%%
tag := "vol1-ch03-s6"
%%%



你可能注意到：`hello` 没写类型，`add1` 的参数却写了。规则是：*Lean 永远知道每个表达式的类型*（这叫类型推断），但函数参数的类型推断不出来——你写 `def add1 n := n + 1`，Lean 无法确定 `n` 该是什么，必须你告诉它。定义体、字面量这些"有内容可看"的地方，标注可以省；参数这种"只有名字"的地方，标注不能省。

实务建议：给所有顶层定义写上完整的类型标注，哪怕能省。标注是写给未来的你和其他读者的文档，也是一道保险——如果实现和标注对不上，Lean 会在定义处立刻报错，而不是让错误漂流到五十行开外的调用点。

两个 `#check` 的小技巧值得记住：

```lean
#check add1       -- add1 (n : Nat) : Nat    （显示定义签名）
#check (add1)     -- add1 : Nat → Nat         （加括号，显示函数类型）
```

不加括号，看到的是"定义长什么样"；加上括号，把函数当普通表达式看，看到的是它的类型。在 Infoview 里多用 `#check`，就像学外语时多查词典——读别人代码时它是最顺手的工具。

# 3.3 小集合里的大智慧
%%%
tag := "vol1-ch03-s7"
%%%



认识了标量，该认识容器了。这一节介绍四个内置常客，它们个个简单，组合起来却能表达你日常编程里九成以上的数据结构。

## 3.3.1 List、Option、Prod、Sum
%%%
tag := "vol1-ch03-s8"
%%%



*`List`*：链表，方括号字面量，里面所有元素同一类型：

```lean
def primesUnder10 : List Nat := [2, 3, 5, 7]

#eval primesUnder10.length    -- 4
#eval primesUnder10.head?     -- some 2
```

*`Option`*： Lean 表达"可能没有"的方式。它只有两个样子：`some x`（有，是 x）或 `none`（没有）。注意第二行 `head?` 的返回值不是 `2` 而是 `some 2`——取列表头部可能失败（空列表没有头），所以返回类型是 `Option Nat` 而不是 `Nat`：

```lean
#eval ([] : List Int).head?   -- none（空列表没有头）
```

这就是 Lean 对付"空指针"这一史诗级 bug 源泉的办法：*把"可能没有"写进类型*。看到 `Option Nat`，类型系统就强制你处理 `none` 的情况，想忘都忘不掉。命名约定也要记住：可能失败的操作带 `?` 后缀返回 `Option`（`head?`）；带 `!` 后缀的（`head!`）失败时直接崩溃，慎用；带 `D` 后缀的（`headD`）要你提供一个默认值兜底。

*`Prod`（积类型，元组）*：把两个值捆在一起，两个都要。类型写作 `α × β`（`\times`），值写作 `(a, b)`：

```lean
def fives : String × Int := ("five", 5)

#eval fives.1    -- "five"
#eval fives.2    -- 5
```

*`Sum`（和类型）*：二选一，左或右。类型写作 `α ⊕ β`（`\oplus`），值是 `Sum.inl a`（左边）或 `Sum.inr b`（右边）。什么时候用？当一种东西有两种互斥的形态。比如宠物名字，猫用一套名册，狗用另一套：

```lean
def PetName : Type := String ⊕ String

def howManyDogs (pets : List PetName) : Nat :=
  match pets with
  | [] => 0
  | Sum.inl _ :: morePets => howManyDogs morePets + 1
  | Sum.inr _ :: morePets => howManyDogs morePets

#eval howManyDogs [Sum.inl "Spot", Sum.inr "Tiger", Sum.inl "Rex"]  -- 2
```

这里第一次出现了 `match`（模式匹配）和递归——别慌，第 4、5 章会把它们讲透。现在只需读出大意：`match` 逐个检视列表的形态，遇到空列表就停，遇到 `Sum.inl`（狗）就计数加一，遇到 `Sum.inr`（猫）就跳过。你能感受到"按形态分类讨论"的味道就够了。

## 3.3.2 小项目：写一个安全的"找列表最大值"
%%%
tag := "vol1-ch03-s9"
%%%



把四位常客串起来用一次。需求：找列表最大值。朴素做法在空列表上会崩溃（很多语言的 `max()` 就是这么崩的），我们的做法是让类型说实话——返回 `Option Nat`，空列表给 `none`：

```lean
def listMax? (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none                          -- 空列表没有最大值，如实说
  | x :: rest => some (rest.foldl max x) -- 以首元素为擂主，挨个挑战

#eval listMax? [3, 1, 4, 1, 5, 9, 2, 6]   -- some 9
#eval listMax? [7]                         -- some 7
#eval listMax? ([] : List Nat)             -- none
```

`x :: rest` 读作"x 接在 rest 前面"，是列表的构造形态（`::` 就是别的语言里的 cons）。`foldl` 是"左折叠"：`rest.foldl max x` 的意思是"以 `x` 为当前擂主，把 `rest` 里的元素挨个拿来用 `max` 挑战，留下最后的擂主"。折叠是函数式编程的瑞士军刀，求和、求积、计数、最大值全是它；第 5 章学会递归之后，你自己也能把它写出来，这里先凭直觉用一次。

这个函数值得和上一节的约定对照着看：返回 `Option`、名字带 `?`，调用方拿到结果就必须处理"列表是空的"这一可能——安全的代码不是小心翼翼写出来的，是被类型逼着写出来的。

# 动手试试
%%%
tag := "vol1-ch03-s10"
%%%



1. *模仿*：定义函数 `square (n : Nat) : Nat`，返回 `n` 的平方。用 `#eval square 12` 验证，应该得到 `144`。然后 `#check (square)` 看看它的类型。
2. *模仿+组合*：用 `twice` 和 lambda 写一个表达式，把 `10` 翻倍两次（提示：`twice (fun x => x * 2) 10`，想想结果是多少再 `#eval` 验证）。再试试 `twice twice` 能不能通过类型检查——它该收什么类型的参数？
3. *破坏式练习*：把 `#eval String.append "it is "` 写进文件（注意 `String.append` 只给了一个参数）。Lean 会报 `could not synthesize a Repr or ToString instance for type String → String`。逐词读这条错误：`String.append "it is "` 部分应用后还是一个 `String → String` 的函数，而 `#eval` 需要把结果显示出来，函数没有显示方法——这就是"没有 ToString 实例"的含义。把这条错误信息和柯里化联系起来想一遍。
4. *破坏式练习*：写 `#eval ([] : List Nat).head!` 运行一下（会崩溃，这正是 `!` 后缀的含义），再换成 `.head?` 对比。然后把 `#eval [].head?`（不给空列表标类型）写进去，读一读 `don't know how to synthesize implicit argument` 这条错误——空列表没有元素，Lean 推不出它该是什么类型的列表。
5. *创造*：不用 `foldl`，仿照 `howManyDogs` 的递归模式，写一个 `listMaxRec?` 完成同样的功能（提示：把"两个候选里较大的那个"留在列表头上继续递归，`termination_by` 的知识第 5 章才讲，卡住了就先读参考解答）。

## 参考解答
%%%
tag := "vol1-ch03-s11"
%%%



```lean
-- 练习 1
def square (n : Nat) : Nat := n * n
#eval square 12          -- 144
#check (square)          -- square : Nat → Nat

-- 练习 2
#eval twice (fun x => x * 2) 10   -- 40（10 → 20 → 40）
-- twice twice 通不过：twice 的参数 f 类型是 Nat → Nat，
-- 而 twice 自己是 (Nat → Nat) → Nat → Nat，类型对不上。

-- 练习 5（参考做法：把较大者顶在列表头上继续比）
def listMaxRec? (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | [x] => some x                        -- 只剩一个，就是答案
  | x :: y :: rest =>
      listMaxRec? (max x y :: rest)      -- 每轮淘汰一个，列表变短
termination_by xs.length                 -- 列表长度每轮减一，必终止

#eval listMaxRec? [3, 1, 4, 1, 5, 9, 2, 6]  -- some 9
#eval listMaxRec? ([] : List Nat)           -- none
```

`termination_by xs.length` 是告诉 Lean 的终止性检查器："每次递归调用，这个度量都在严格变小"。为什么 Lean 要你操这个心、它怎么检查——第 5 章的主菜就是这个。

# 本章小结
%%%
tag := "vol1-ch03-s12"
%%%



- Lean 里没有语句，一切皆表达式，求值就是把表达式替换为它的值。
- `Nat` 无符号、减法截断到 0；`Float` 是 IEEE 754 双精度，显示只保留 6 位小数会"障眼"，精确计算用 `Rat`。
- 函数是第一公民：`def` 定义、`fun x => ...` 匿名、多参数函数全部柯里化，部分应用得到新函数。
- Lean 永远知道每个表达式的类型（推断），但参数标注不能省；`#check` 查类型，`#eval` 看值。
- `List`/`Option`/`Prod`/`Sum` 四个容器覆盖日常建模的大半；`Option` 把"可能失败"写进类型，命名约定 `?`/`!`/`D` 分清楚。

# 下一站
%%%
tag := "vol1-ch03-s13"
%%%



四位容器常客都是 Lean 内置的，但你自己的数据怎么办？下一章我们学 `structure`（结构体）和 `inductive`（归纳类型）——亲手造类型的两块基石，造完你就会发现 `List`、`Option` 们也不过是用同样的积木搭出来的。急着写递归的读者可以直接翻到第 5 章，但建议按顺序来：先会造数据，再会拆数据。

```lean
end ChVol1Ch03
```
