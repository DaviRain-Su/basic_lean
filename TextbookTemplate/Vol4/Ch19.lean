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

#doc (Manual) "第19章 进阶双翼：类型类深入与元编程一瞥" =>

%%%
tag := "ch-19"
file := "ch-19"
%%%

```lean
namespace ChVol4Ch19
```

> *本章地图*
> - *前置章节*：第 6 章（类型类入门）、第 7 章（Monad）。如果你跳过了它们，只需要知道：`class` 声明一组可重载的操作，`instance` 为具体类型登记实现，函数用方括号 `[ToString α]` 声明"这个类型必须登记过这个能力"。
> - *你将学到*：实例推断引擎到底是怎么替你"查表"的；如何从零设计一个自己的类型类并处理推断死角；以及 Lean 最不像话的一个事实——这门语言的大部分语法和全部策略，都是用它自己写的宏。
> - *预计阅读时间*：约 45 分钟（含练习）。

先问一个你早就该问的问题。

```lean
#eval toString [1, 2, 3]    -- "[1, 2, 3]"
```

这行代码从第 3 章用到现在，一切如常。但停下来想想：`toString` 需要 `ToString` 实例，你从没给 `List Nat` 写过任何实例——谁让它能工作的？再加大难度：

```lean
#eval toString [[1], [2, 3]]     -- "[[1], [2, 3]]"
#eval toString (some [1, 2])     -- "some [1, 2]"
```

`List Nat` 的列表的列表、`Option` 套 `List`，全都能打印。标准库不可能为"列表的列表的 `Option`"这种无穷多种组合逐个登记实例。答案只有一个：*实例不是查出来的，是搜出来的*。本章的第一只翅膀，就是把这台搜索引擎拆开给你看。第二只翅膀更狂一点：我们会亲眼看到，连 `toString` 背后的语法、`by` 后面的策略，都是 Lean 用 Lean 自己写出来的。

# 19.1 类型类进阶
%%%
tag := "vol4-ch19-s1"
%%%



## 19.1.1 实例推断：一台顺链爬的搜索引擎
%%%
tag := "vol4-ch19-s2"
%%%



第 6 章我们说实例约束是"自动查的表"，这个说法对单跳成立，对多跳就太简陋了。看 `toString [[1], [2, 3]]` 实际发生的事：

1. 目标：找 `ToString (List (List Nat))`。
2. 引擎翻到一条登记的实例：`instance [ToString α] : ToString (List α)`——"只要元素类型能打印，列表就能打印"。匹配成功，但这条实例自带一个新目标：`ToString (List Nat)`。
3. 同一条实例再匹配一次，又生出一个目标：`ToString Nat`。
4. `ToString Nat` 是登记在册的原子实例，收工。

把实例推断想象成一台搜索引擎：每条 `instance` 声明是一张网页，实例参数里的约束 `[ToString α]` 是页面上指向下一张网页的链接，引擎从查询词出发顺着链接爬，爬到没有外链的页面就算到站；爬进死胡同就退回来换一条路（回溯）。这个比喻帮你理解多跳，但要在两处打折扣：其一，引擎索引的不是整个互联网，只是当前作用域里登记过的实例表；其二，它有搜索深度和规模的硬上限——实例链设计得太绕，你会收到 `maximum recursion depth has been reached` 之类的报错，那不是网页不存在，是爬虫累趴了。

想让引擎把搜索结果亮出来给你看，用 `#synth`：

```lean
#synth ToString (List Nat)
-- instToStringList    （引擎找到的那条实例的名字）

#synth ToString (Option (List Nat))
-- instToStringOption   （外层是 Option 的实例，Nat 那一跳被它内部消化了）
```

`#synth` 是调试实例推断的探照灯：报错了先 `#synth` 一个更小的目标，看链子在第几跳断掉。

搜索偶尔会分叉：同一个目标有两条以上的实例路径都能走通，先走哪条？Lean 给每条实例一个优先级数字（默认 1000），数字大的先试。写实例时可以压低优先级：

```
instance (priority := low) : 某兜底实例   -- 语法示意，19.1.2 有完整例子
```

`low` 表示"实在没别的路再来找我"，专门用于兜底实例。本章 19.1.2 会真的用到它。

还有一个更隐蔽的岔路问题，社区叫它 *diamond*（菱形）：假设类型类 `C` 同时继承 `A` 和 `B`，而 `A`、`B` 又各自继承自 `D`——`D` 从两条路抵达 `C`，像菱形的两条边。如果两条路带上去的 `D` 实现不是同一份，那 `C` 的用户看到的 `D` 行为就成了抽签。Lean 的规矩很干脆：同一份 `D` 必须定义上完全一致，否则编译不过。标准库的类层级处处遵守这条规矩——回忆第 7 章的链：`Monad` 继承 `Applicative`，`Applicative` 继承 `Functor`。假如哪天你想让 `Monad` 图省事再直接继承一次 `Functor`，菱形就成形了，而你必须保证直接给的那份 `Functor` 和经由 `Applicative` 上来的那份是同一块砖。这一节只给你直觉：自己设计类层级时，*继承越少越好，共同的祖先越薄越好*。

把这一小节压成几条设计原则，后面马上要用：

- 一个类只描述一种能力，类越小越好组合。
- 同一个（类型，类）组合全局只登记一份实例——登记两份，引擎搜到哪份看你的运气。
- 实例尽量由类型的作者或类的作者提供；第三方硬塞的"孤儿实例"是冲突的温床。
- 需要兜底时，把兜底实例标成 `priority := low`，别让它抢具体实例的道。

## 19.1.2 完整走一遍：设计 `Sample` 类型类
%%%
tag := "vol4-ch19-s3"
%%%



光讲原则太空，我们从头造一个类型类，把上面的每条原则都踩一遍。*需求*：写示例、写文档、写测试夹具时，经常需要"这个类型随便给我一个像样的值"——`Nat` 给个 `42`，`String` 给个 `"你好"`，列表给个一俩元素的样例。我们希望这个能力对*任意类型*可用，包括我们还没见过的组合。

第一步，先写使用代码，假装这个能力已经存在。这是设计类型类最顺手的姿势——从用户的愿望倒推：

```
-- 愿望：任何登记过的类型都能交出示例值
#eval (Sample.sample : Nat)            -- 期待：某个 Nat，比如 42
-- 现在当然报错：unknown identifier 'Sample'
```

错误信息就是设计任务书：我们需要一个叫 `Sample` 的类，一个叫 `sample` 的方法。第二步，定义类：

```lean
class Sample (α : Type) where
  sample : α   -- 交出这个类型的一个示例值
```

诚实交代：标准库里已有近亲 `Inhabited`（提供"默认值" `default`）。我们故意重造这个轮子，因为造轮子的过程就是本章要教的东西——而且 `Inhabited` 的语义是"随便给一个，通常是零值"，`Sample` 的语义是"给一个适合演示的、像样的值"，两者并不重复。

第三步，登记实例。先给原子类型：

```lean
instance : Sample Nat where
  sample := 42

instance : Sample String where
  sample := "你好，Lean"
```

再给结构类型——这是关键一跃，实例参数里带约束：

```lean
instance [Sample α] : Sample (List α) where
  sample := [Sample.sample]   -- 这个 Sample.sample 用的是 α 的实例

instance [Sample α] [Sample β] : Sample (α × β) where
  sample := (Sample.sample, Sample.sample)
```

读这两条声明的方式和 19.1.1 的爬虫完全一致："只要 `α` 登记过 `Sample`，`List α` 就登记 `Sample`。"登记完这两条，引擎立刻能爬出你从没写过的组合：

```lean
#eval (Sample.sample : List Nat)              -- [42]
#eval (Sample.sample : Nat × String)          -- (42, "你好，Lean")
#eval (Sample.sample : List (Nat × String))   -- [(42, "你好，Lean")]
```

连函数类型都能给示例——常量函数：

```
instance [Sample β] : Sample (α → β) where
  sample := fun _ => Sample.sample

#eval (Sample.sample : Nat → String) 7   -- "你好，Lean"
```

第四步，处理推断死角。死角分两种。第一种是"懒得逐个登记"：很多类型已有 `Inhabited`，示例值直接用默认值就挺好。这时兜底实例配低优先级登场：

```lean
instance (priority := low) [Inhabited α] : Sample α where
  sample := Inhabited.default

#eval (Sample.sample : Float)   -- 0.000000（没专门登记过，走兜底）
#eval (Sample.sample : Bool)    -- false
#eval (Sample.sample : Nat)     -- 仍是 42：具体实例优先级更高，兜底抢不到道
```

最后一条 `#eval` 把 19.1.1 的原则落了地：`Nat` 有两条路可走（专门的 `Sample Nat` 和 `Inhabited` 兜底），引擎先试优先级高的，`42` 胜出。如果没有 `(priority := low)`，两条路同优先级，行为就交给声明顺序决定——那种代码你敢写，别人不敢读。

第二种死角是真的没路：

```lean
structure Secret where
  code : Nat

-- #eval (Sample.sample : Secret)
-- failed to synthesize
--   Sample Secret
```

`failed to synthesize` 是老朋友了（第 6 章见过），翻译过来：爬虫翻遍了实例表，没有任何链接通向 `Secret`。修复方式就是补一张登记：

```
instance : Sample Secret where
  sample := ⟨7⟩

#eval (Sample.sample : Secret)         -- { code := 7 }
#eval (Sample.sample : List Secret)    -- [{ code := 7 }]（List 那条实例自动生效）
```

注意最后那行：`List Secret` 的示例值我们没有写过任何代码，它是 `Sample Secret` 和 `Sample (List α)` 两条实例爬出来的。这就是类型类设计的复利——每登记一份原子实例，所有容器实例自动升级。

# 19.2 元编程一瞥
%%%
tag := "vol4-ch19-s4"
%%%



## 19.2.1 宏：语法是可以自己造的
%%%
tag := "vol4-ch19-s5"
%%%



换个开场问题：`+++` 这个运算符 Lean 有吗？没有。那它能被发明出来吗？一行：

```lean
infixl:65 " +++ " => Nat.add

#eval 1 +++ 2            -- 3
#eval 10 +++ 20 +++ 3    -- 33（infixl 表示左结合：先算 10 +++ 20）
```

`infixl` 声明一个新中缀记法，`65` 是结合优先级（决定它和 `+`、`*` 谁抓得更紧）。这一行背后已经是宏了——`infixl` 命令本身就是用宏机制实现的语法糖。想看看不套糖衣的原生形态，用 `syntax` + `macro_rules` 自己造一对括号：

```lean
syntax "sum[" term,* "]" : term

macro_rules
  | `(sum[ $xs,* ]) => `(List.sum [ $xs,* ])

#eval sum[1, 2, 3]    -- 6
#eval sum[10, 20] + 1 -- 21
```

逐块拆解。`syntax` 声明一种新的语法形状：字面 `sum[` 开头，逗号分隔的任意多个 `term`，`]` 收尾。`macro_rules` 是*作用在语法树上的模式匹配*（第 5 章的模式匹配作用于值，这里作用于代码）：左边的 `` `(sum[ $xs,* ]) `` 是匹配模式，`$xs` 把捕获到的子表达式绑成变量；右边 `` `(List.sum [ $xs,* ]) `` 是产出——反引号加括号叫准引用（quote），意思是"照着这个形状拼一棵新语法树"，`$xs` 处把捕获的代码原样塞回去。

所以 `sum[1, 2, 3]` 在编译期被*展开*成 `List.sum [1, 2, 3]`，然后才轮到类型检查。这个顺序值得记住：宏展开在前，类型检查在后。意味着两件事：好消息是宏产出的代码享受和手写代码完全一样的检查，没有"宏魔法豁免"；坏消息是类型错误的报错指向的是*展开后*的代码——这正是本章破坏式练习要让你亲身体会的。

## 19.2.2 这门语言自己扩展自己
%%%
tag := "vol4-ch19-s6"
%%%



宏已经够惊人了，但它在 Lean 元编程的版图里只是前厅。看一眼真正的后院：

```
theorem two_plus_two : 2 + 2 = 4 := by omega

#print two_plus_two
-- theorem two_plus_two : 2 + 2 = 4 :=
--   of_eq_true (eq_true (Nat.le_of_eq ...))
```

`omega` 是你在第 13 章用熟的算术策略。`#print` 揭开了它的底牌：`omega` 是一个*用 Lean 写的程序*，它在编译期读你的目标、跑一套算法、最后交出一个普普通通的证明项——就是 `#print` 打出来的那坨东西。策略不享受任何内核特权：它交的货和手写 `exact` 的货走同一条内核流水线，被同一套规则逐条核对。这就是为什么策略写错了不会动摇 Lean 的可靠性——骗子策略顶多交不出货，交不出货内核就不收货。

写策略的门槛也因此低得不像话。三行，给你的策略库添一个新成员：

```lean
macro "done!" : tactic => `(tactic| rfl)

example : 2 + 2 = 4 := by done!
```

`done!` 就是 `rfl` 的马甲，但结构是完整的：声明一个策略语法，宏展开成已有的策略块 `` `(tactic| rfl) ``。Mathlib 里那些威名赫赫的策略——`ring`（环等式）、`linarith`（线性算术）、`aesop`（通用搜索）——全都是这个结构的放大版：用 Lean 写的 Lean 程序，读语法树、算证明、交证明项。（这几个策略由 Mathlib 提供，需在 Mathlib 项目中运行，核心库没有。）

代码在 Lean 里是一等数据这件事，可以再看一眼它的类型：

```lean
#check @Lean.Expr.app
-- Lean.Expr.app : Lean.Expr → Lean.Expr → Lean.Expr
```

`Lean.Expr` 是表示 Lean 表达式语法树的归纳类型，`app` 是"函数应用"节点的构造子。元程序就是对这些树做模式匹配、变换、组装的普通函数——它们跑在 `Lean.Elab.TacticM` 这样的 Monad 里，第 7 章学的 `do` 记法、`>>=` 在这里原样服役。语言的核心很小（内核只认那一套类型论规则），其余的一切——记法、命令、策略、自动化——都是社区用元编程长出来的。你刚才写的 `sum[...]` 和 `done!`，和 Mathlib 的 `ring` 之间只有工程量的差距，没有物种的差距。

这一节给的是地图，不是徒步路线。真想上路，官方参考手册有专门的元编程章节，下一章的资源清单会把路标插全。

# 动手试试
%%%
tag := "vol4-ch19-s7"
%%%



1. *（模仿）* 给 `Sample` 家族补 `Option` 实例：只要 `α` 有示例，`Option α` 的示例就是 `some` 包一下。完成后 `#eval (Sample.sample : Option (List Nat))` 应得 `some [42]`。
2. *（破坏式）* 把 19.1.2 里 `Secret` 的 `Sample` 实例注释掉，执行 `#eval (Sample.sample : List Secret)`。报错是 `failed to synthesize Sample Secret`——注意它断在哪一跳：引擎不是找不到 `List` 的实例，而是 `List` 实例要求 `Secret` 先登记。再用 `#synth Sample (List Secret)` 复核，然后恢复实例。
3. *（破坏式）* 对 19.2.1 的 `sum[...]` 宏执行 `#eval sum[true]`。错误信息会是 `List.sum [true]` 上的类型 mismatch——报错的代码你根本没写过，它是宏展开的产物。解读练习：从报错里反推出"宏把我写的 `sum[true]` 变成了什么"，并回答：为什么错误不指向 `true` 本身，而指向展开后的 `List.sum` 调用？（提示：宏展开在前，类型检查在后。）
4. *（创造）* 设计宏 `twice e`，展开为 `e ++ e`。要求 `#eval twice "ab"` 得 `"abab"`、`#eval twice [1, 2]` 得 `[1, 2, 1, 2]`。提示：仿照 `sum[...]` 的两行结构，语法形状是 `twice` 后跟一个 `term`。
5. *（观察）* 对完整版 `Sample`（含兜底实例）执行 `#synth Sample (Nat → List String)`，看引擎交出的实例长什么样；再用 `#eval (Sample.sample : Nat → List String) 0` 验证它确实能跑。

## 参考解答
%%%
tag := "vol4-ch19-s8"
%%%



```lean
-- 练习 1
instance [Sample α] : Sample (Option α) where
  sample := some Sample.sample

#eval (Sample.sample : Option (List Nat))    -- some [42]
#eval (Sample.sample : Option (Option Nat))  -- some (some 42)

-- 练习 2：恢复实例即可；要点是报错断在最里层那一跳
-- 练习 3：sum[true] 展开为 List.sum [true]，
--   List.sum 要求 [Add α] [Zero α]，Bool 两样都没有，于是类型检查在展开后的代码上报错

-- 练习 4
syntax "twice " term : term

macro_rules
  | `(twice $e) => `($e ++ $e)

#eval twice "ab"    -- "abab"
#eval twice [1, 2]  -- [1, 2, 1, 2]

-- 练习 5：先跑通前面所有实例定义，再执行
#eval (Sample.sample : Nat → List String) 0   -- ["你好，Lean"]
```

# 本章小结
%%%
tag := "vol4-ch19-s9"
%%%



- 实例推断是一台搜索引擎：`instance` 的约束是链接，多跳类型（列表的列表、`Option` 套列表）靠递归搜索自动装配，`#synth` 是探照灯。
- 多条路都能走通时，优先级高的实例先走；兜底实例记得 `(priority := low)`；菱形继承要求两条路带同一份祖先实现。
- 设计类型类的完整流程：先写使用代码 → 定义 `class` → 登记原子实例 → 写带约束的容器实例 → 用兜底实例和低优先级处理死角。
- 宏是作用在语法树上的模式匹配，`syntax` 定形状、`macro_rules` 定展开；展开在前，类型检查在后，报错会指向展开后的代码。
- 策略是用 Lean 写的元程序，产物是内核复核的证明项；你和 `ring`、`omega` 的作者用的是同一套工具。

# 下一站
%%%
tag := "vol4-ch19-s10"
%%%



两只翅膀都展开了，接下来该落地：第 20 章是全书收官——用 `lake` 组织一个真实的多文件项目，然后给你三条继续前行的路线（软件验证、数学形式化、语言工具开发）和一份资源清单。如果你读这一章时手痒想立刻写个像样的东西，可以直接翻到 20.1 把项目骨架搭起来；类型类和元编程的深入路标，也会在 20.2 等你。

```lean
end ChVol4Ch19
```
