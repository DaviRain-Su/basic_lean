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

#doc (Manual) "第5章 模式匹配与递归：函数式的心跳" =>

%%%
tag := "ch-05"
file := "ch-05"
%%%

```lean
namespace ChVol1Ch05
```

> *本章地图*
> - *前置章节*：第 4 章（归纳类型）。如果你跳过了它，只需要知道一件事：我们定义过一个表达式类型 `Expr`，它有四个构造子——`num` 包着一个自然数，`plus`、`minus`、`times` 各带两棵子表达式，拼起来是一棵"表达式树"。
> - *你将学到*：`match` 怎么按构造子拆数据；编译器如何免费替你检查漏写的分支；递归函数为什么必须"收敛"；当编译器看不出收敛时，`termination_by` 和 `decreasing_by` 怎么帮它；最后把第 4 章的表达式树真正算出值来，完成第一个"小程序"闭环。
> - *预计阅读时间*：约 40 分钟（含练习）。

第 4 章结束时，我们造出了一棵漂亮的表达式树，但它还是个标本——能看，不能动。`#eval` 一棵 `plus` 树，Lean 只会把树原样吐回来。怎么让这棵树"活"过来，算出它代表的那个数？

如果你来自 C 或 Java，第一反应大概是一串 `if-else`：判断节点类型，取字段，递归处理子节点。这条路在 Lean 里走得通，但写法完全不同：没有"类型判断"这回事，取而代之的是一个看起来朴素、实则身兼三职的语法——`match`。它同时是分流器、拆箱刀和保险丝。这一章我们就把它的三重身份一一拆开看，最后用它给表达式树写一个求值器。

# 5.1 match：按形状拆数据
%%%
tag := "vol1-ch05-s1"
%%%



## 5.1.1 模式匹配语法全览
%%%
tag := "vol1-ch05-s2"
%%%



先看一个最小的例子。你可能不知道，`Nat` 本身就是一个归纳类型，只有两个构造子：`Nat.zero`（零）和 `Nat.succ n`（n 的后继，也就是"比 n 大 1"）。所有的自然数都是这两种"形状"之一，所以对 `Nat` 做拆解，就是问：你是零，还是某个数的后继？

```lean
def isZero (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => false

def pred (n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero   -- 0 的前驱约定为 0
  | Nat.succ k => k        -- k 是从构造子里拆出来的"前任"

#eval pred 5    -- 4
#eval pred 0    -- 0
```

注意 `pred` 的第二个分支干了什么：它不只在问"你是不是后继"，还顺手把后继里包着的那个数取出来，起了个名字叫 `k`。这就是 `match` 的第一重身份：*一次动作，既判断形状，又拆出零件*。每个竖线 `|` 开头的是一个分支，左边是"模式"（pattern），右边 `=>` 之后是这个形状下该做的事。

打个比方：`match` 像机场安检的闸机加 X 光机——闸机按机票类型分流（判断是哪个构造子），X 光机把行李里的东西摆到传送带上（把字段绑定到名字）。这个比喻在哪里失效？闸机是旅客到了才决定开哪条道，而 `match` 在编译期就必须把所有可能的道都排布好——漏一条，编译直接失败。这是下一节的主角。

模式还可以嵌套，一次看进构造子的"肚子"里。比如"至少为 2"这个判断，光看顶层形状不够，得看两层：

```lean
def atLeastTwo (n : Nat) : Bool :=
  match n with
  | Nat.succ (Nat.succ _) => true   -- "某个后继的后继"，即 ≥ 2
  | _ => false

#eval atLeastTwo 1   -- false
#eval atLeastTwo 2   -- true
```

分支从上到下依次尝试：`Nat.succ (Nat.succ _)` 匹配不上才轮到兜底的 `_`。嵌套模式只是语法糖，你总能用两层 `match` 写出来，但层数一多就知道糖有多甜了。

模式不只能写构造子，还能写字面量和"随便什么都行"的通配符 `_`：

```lean
def startsWithZero (xs : List Nat) : Bool :=
  match xs with
  | [] => false        -- 空表没有开头
  | 0 :: _ => true     -- 字面量 0 也能当模式；_ 表示"我不关心这是啥"
  | _ :: _ => false

#eval startsWithZero [0, 1, 2]   -- true
#eval startsWithZero [7, 0]      -- false
```

三个分支从上到下依次尝试，匹配上哪个就走哪个。`_` 匹配任何东西但不给它起名字——当你只需要形状、不需要零件时用它，这是Lean社区的铁律式习惯：能写 `_` 就不起名字，读者一眼看出哪些值被用到了。

模式还有一块短板：它只能描述"形状"，描述不了"数值条件"。"大于 10"不是一个形状。这类条件交给分支右边的 `if`，充当守卫：

```lean
def describe (n : Nat) : String :=
  match n with
  | 0 => "零"
  | 1 => "壹"
  | k => if k < 10 then "一位数" else "多位数"

#eval describe 0     -- "零"
#eval describe 7     -- "一位数"
#eval describe 42    -- "多位数"
```

分工很清晰：模式负责"它是怎么构造出来的"，`if` 负责"它满不满足某个条件"。回忆第 3 章说过 `if` 在 Lean 里是表达式而不是语句，所以它能直接出现在分支右边，整个 `match` 仍然是一个表达式。

最后一件趁手的工具：一次匹配多个值。嵌套的 `match` 写起来又臭又长，把判别式用逗号并列起来就行：

```lean
def sameLength (xs : List α) (ys : List β) : Bool :=
  match xs, ys with
  | [], [] => true
  | _ :: xs', _ :: ys' => sameLength xs' ys'
  | _, _ => false

#eval sameLength [1, 2] ["a", "b"]      -- true
#eval sameLength [1, 2, 3] ["a"]        -- false
```

每个分支里的模式也对应地用逗号排开，按位置一一匹配。第三个分支的两个 `_` 接住所有"一空一非空"的情况。这个函数顺便演示了递归：对两个列表的"尾巴"再调用自己。递归正是下一节的主角，我们先解决一个更紧迫的问题。

## 5.1.2 编译器帮你查漏：穷举性检查是免费的保险
%%%
tag := "vol1-ch05-s3"
%%%



来做一个小实验：把 `isZero` 的第二个分支删掉，只留 `Nat.zero => true`，然后编译。

```
def isZeroBad (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
```

Lean 拒绝编译，错误信息大意是：

```
missing cases:
isZeroBad (Nat.succ _)
```

`missing cases`——缺少的情形。它甚至贴心地把你漏掉的那个模式打了出来：`Nat.succ _`。这不是警告，是错误。`match` 必须穷尽被匹配类型的所有构造子，一个都不能少。

初学时你可能觉得这是洁癖。但把眼光放远一点：假设三个月后你给 `Expr` 加了第五个构造子 `div`（除法），项目里散布着七八个对 `Expr` 的 `match`。在动态语言里，你得靠记忆和测试找出所有漏改的地方；在 Lean 里，编译器会把每一处 `missing cases: ... (Expr.div _ _)` 挨个指给你看。*增加数据形状时，穷举性检查就是一份自动维护的待办清单*。写 `match` 时用 `_` 兜底虽然能过关，但也把这份保险作废了——能列尽构造子时就别用 `_`，这是用麻烦换安全的经典交易。

# 5.2 递归与终止性
%%%
tag := "vol1-ch05-s4"
%%%



## 5.2.1 递归函数写法与 Lean 的终止性检查
%%%
tag := "vol1-ch05-s5"
%%%



Lean 的纯代码里没有 `for`、没有 `while`，循环的工作全由递归承担。比如"判断一个自然数是不是偶数"，套路是*结构递归*：先回答最小形状（基例），再把大形状化归到小形状。

```lean
def even (n : Nat) : Bool :=
  match n with
  | Nat.zero => true               -- 0 是偶数
  | Nat.succ k => not (even k)     -- n+1 的奇偶与 n 相反

#eval even 10   -- true
#eval even 7    -- false
```

逻辑链条是：0 是偶数；`k + 1` 是偶数当且仅当 `k` 是奇数。每次递归调用的参数 `k` 都是原参数 `n` 拆出来的零件——严格地"更小"。再来一个，手工实现加法：

```lean
def plus (n : Nat) (k : Nat) : Nat :=
  match k with
  | Nat.zero => n
  | Nat.succ k' => Nat.succ (plus n k')

#eval plus 3 2   -- 5
```

现在的问题是：凭什么保证递归会停下来？在大多数语言里，答案是"凭你的自觉"；在 Lean 里，答案是"凭编译器的检查"。这就引出本章最重要的一个"为什么"——

*Lean 为什么非要管终止性？* 先剧透第二卷的核心等式：在 Lean 的世界里，程序就是证明，类型就是命题。一个类型为 `False`（假命题）的"函数"如果真的存在，就等于证明了假命题，整个逻辑体系当场崩塌。而如果不终止的函数被放行，下面这个"证明"就能蒙混过关：

```
-- 假如 Lean 不管终止性，这行"定义"将会通过：
def bad : False := bad
-- 一个死循环，摇身一变成了"假命题的证明"
```

所以 Lean 立下铁律：*所有函数必须终止*。编译器如何检查？它内置了一个终止性检查器，对上面这种"每次递归都作用在构造子拆出来的更小零件上"的结构递归，它能自动看出收敛。一旦看不出来，就拒绝定义：

```
def evenLoops (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => not (evenLoops n)   -- 注意：对原参数 n 递归！
```

```
fail to show termination for
  evenLoops
with errors
failed to infer structural recursion:
Cannot use parameter n:
  failed to eliminate recursive applications
  ...
```

错误信息的关键句是 `fail to show termination`（无法证明终止）。这个函数在数学上显然是死循环——`evenLoops 5` 会调用 `evenLoops 5` 自己——被拦下来天经地义。但下一节你会看到，有些明明会停的函数也会被拦，因为检查器只会一招：看递归参数是不是构造子拆出来的零件。

打个比方：终止性检查器是一位眼神不太好的扶梯检修员。他验收扶梯的铁标准是每级台阶都必须比上一级矮（结构递归）；你的扶梯明明一路向下，但台阶排法花哨一点，他就看不出来，坚持拉闸。这时你不能跟他吵架，只能递给他一张纸条，白纸黑字写下"请看这个数，它每步都在变小"——这张纸条就是 `termination_by`。

（插一句例外：实在要写可能不终止的程序，比如一个永不退出的服务器主循环，可以把定义标记为 `partial`。但 `partial` 函数被挡在了证明世界的大门外——它不能被用来构造证明。第一卷我们几乎用不到它。）

## 5.2.2 `termination_by`：当编译器看不出你在收敛
%%%
tag := "vol1-ch05-s6"
%%%



来看最大公约数。欧几里得算法一句话就能写完：`gcd a b = gcd b (a % b)`，直到 `b` 为 0。余数每步都在严格变小，这算法两千多年前就被证明会停。但把它直接写给 Lean：

```
def gcd (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd b (a % b)
```

编译器拒绝：`fail to show termination`。为什么？递归参数 `a % b` 不是 `b` 的构造子零件——它是算出来的，检修员的眼神看不懂算术。递纸条吧：

```lean
def gcd_v1 (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd_v1 b (a % b)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

#eval gcd_v1 12 18   -- 6
#eval gcd_v1 7 13    -- 1
```

两行新语法各司其职：

- `termination_by b` 指定*度量*（measure）：请关注 `b` 这个自然数，断言它每次递归都严格减小。自然数不能无限严格递减下去，所以函数必然终止。
- `decreasing_by` 给出"它确实在减小"的证明。这里有个环节绕不过去：递归调用里的第二个参数是 `a % b`，要证 `a % b < b` 必须用到 `b ≠ 0`——而这个事实正好在 `if h : b = 0 then ... else ...` 的 else 分支里，以假设 `h` 的身份躺着。`Nat.mod_lt a (Nat.pos_of_ne_zero h)` 就是在说："`b ≠ 0`（由 `h` 推出 `b > 0`），所以 `a % b < b`（标准库定理 `Nat.mod_lt`）。"

第一次看到 `exact` 会晕，正常。它是*策略*（tactic）——指挥 Lean 一步步搭出证明的指令，是第二卷的主角。现在你只需要知道：`decreasing_by` 后面跟的是一段迷你证明，照抄这个模板就能用。

如果懒得自己猜度量，还有个小彩蛋：把 `termination_by` 写成 `termination_by?`（带问号），Lean 会在 Infoview 里给出它推断出的候选度量，编辑器里点一下就能采纳。初学阶段不妨先让 Lean 猜，猜不中再自己写。

还有一件事值得记住：度量不一定是"某个参数"，可以是任何表达式。比如遍历数组时索引 `i` 在*增大*，但只要度量写成 `arr.size - i`（离终点的距离），它照样在减小。检修员只认"有一个自然数在严格下降"，至于是哪个数、怎么算的，随你指定。

# 5.3 完成表达式计算器：第一个"小程序"闭环
%%%
tag := "vol1-ch05-s7"
%%%



铺垫完毕，回到开场的问题：让表达式树活过来。求值器的思路朴素得像废话——叶子是几就算几，内部节点先把两棵子树算出来再做运算。用 `match` 写出来，每个构造子一个分支：

```lean
inductive Expr where
  | num : Nat → Expr
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | times : Expr → Expr → Expr
  deriving Repr

def eval : Expr → Nat
  | .num n => n
  | .plus a b => eval a + eval b
  | .minus a b => eval a - eval b   -- Nat 截断减法，见下文
  | .times a b => eval a * eval b

-- 1 + 2 * 3，注意 Expr 里没有优先级，树形结构说了算
def ex1 : Expr := .plus (.num 1) (.times (.num 2) (.num 3))

-- (1 + 2) * (10 - 4)
def ex2 : Expr := .times (.plus (.num 1) (.num 2)) (.minus (.num 10) (.num 4))

#eval ex1          -- Expr.plus (Expr.num 1) (Expr.times (Expr.num 2) (Expr.num 3))
#eval eval ex1     -- 7
#eval eval ex2     -- 18
#eval eval (.minus (.num 2) (.num 5))   -- 0
```

这是一份完整可运行的文件，也是你在这本书里的第一个"小程序"：第 4 章定义数据，第 5 章用递归消费数据。值得停下来看三个细节。

第一，`eval` 的写法是 `match` 的语法糖：当一个函数的定义就是"对最后一个参数分情况"时，可以把模式直接写在参数位置上，一个分支一行。它和显式写 `match e with ...` 完全等价，但更清爽。

第二，终止性检查为什么放行？`eval` 的递归调用全部落在子树 `a`、`b` 上——它们正是构造子拆出来的零件，标准的结构递归，检修员一眼就批了。模式匹配和递归在这里咬合得天衣无缝：*归纳类型负责给出"更小"的明确定义，结构递归负责只往更小处走*。这就是本章标题说的"心跳"：拆一下，跳一下，整棵树就活了。

第三，最后一行 `2 - 5` 算出了 `0`，不是 `-3`。还记得第 3 章那个坑吗——`Nat` 是自然数，减到 0 就截断。求值器忠实地继承了这个语义。如果你希望 `minus` 算出负数，得把 `eval` 的返回类型换成 `Int`——改起来不难，动手试试里有。

# 动手试试
%%%
tag := "vol1-ch05-s8"
%%%



1. *数节点*（模仿）。给 `Expr` 写一个 `size` 函数，统计一棵表达式树有多少个节点（每个构造子算 1 个）。验证：`size ex1` 应为 5，`size ex2` 应为 7。
2. *破坏式练习：漏一个分支*。从 `eval` 里删掉 `.minus` 那一行分支，重新编译。读出 `missing cases` 错误，确认它打印的正是你删掉的模式，然后改回去。顺便试试：把 `.minus` 分支改成用 `_` 兜底，编译能过——想想为什么这更危险。
3. *破坏式练习：原地递归*。把 `even` 里的 `even k` 改成 `even n`，读 `fail to show termination` 错误，找出错误信息里指出问题参数的那一行。
4. *优化器*（创造）。写一个 `Expr.optimize`，把 `.plus (.num 0) b` 化简为 `b`、把 `.times (.num 1) b` 化简为 `b`（子树也要递归优化）。用 `#eval` 验证 `optimize` 前后的 `eval` 结果一致——比如 `eval (optimize e)` 和 `eval e` 相等。"优化不改变语义"这句话，我们在第二卷会把它变成一条*定理*并证明它，而不只是 `#eval` 抽查几个例子。
5. *自动度量*（探索）。把 `gcd` 的 `termination_by b` 改成 `termination_by?`，在编辑器里看看 Lean 给出什么建议，采纳它。

# 参考解答
%%%
tag := "vol1-ch05-s9"
%%%



练习 1：

```
def Expr_v2.size : Expr_v2 → Nat
  | .num _ => 1
  | .plus a b => a.size + b.size + 1
  | .minus a b => a.size + b.size + 1
  | .times a b => a.size + b.size + 1
```

练习 2：`missing cases: eval (Expr.minus _ _)`。用 `_` 兜底能编译，但将来给 `Expr` 加新构造子时，编译器不会再提醒你这里缺处理——保险作废。

练习 4（一种写法）：

```
def Expr_v3.optimize : Expr_v3 → Expr_v3
  | .num n => .num n
  | .plus (.num 0) b => b.optimize
  | .plus a b => .plus a.optimize b.optimize
  | .minus a b => .minus a.optimize b.optimize
  | .times (.num 1) b => b.optimize
  | .times a b => .times a.optimize b.optimize
```

注意模式匹配的先后顺序：`.plus (.num 0) b` 必须放在通用的 `.plus a b` 之前，否则永远轮不到它。


# 本章小结
%%%
tag := "vol1-ch05-s10"
%%%



- `match` 身兼三职：判断构造子、拆出字段绑定名字、（配合穷举性检查）保证没有遗漏。
- 模式管形状，`if` 管数值条件；多个值可以并列判别 `match xs, ys with`。
- `match` 必须穷尽所有构造子，漏写就是编译错误——这份"麻烦"在重构时会连本带利还回来。
- Lean 要求所有函数终止，因为不终止的"函数"可以冒充假命题的证明；结构递归自动通过检查，其他情况用 `termination_by` 指定度量、`decreasing_by` 补上证明。
- `Expr` + `eval` 是第一个完整的"定义数据 → 递归处理数据"闭环，这个套路会贯穿全书。

# 下一站
%%%
tag := "vol1-ch05-s11"
%%%



`eval` 算得不错，但它只会算 `Nat`——想换 `Int` 就得整个重写一遍。第 6 章我们给代码装上"类型参数"，让同一个函数服务于一整族类型，顺便认识幕后让 `+`、`==` 能重载的机制：类型类。

```lean
end ChVol1Ch05
```
