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

#doc (Manual) "第8章 IO：与真实世界对话" =>

%%%
tag := "ch-08"
file := "ch-08"
%%%

```lean
namespace ChVol1Ch08
```

> *本章地图*
> - *前置章节*：第 7 章（Monad 与 do 记法）。如果你跳过了它，只需要知道一件事：`do` 块把一串"带效果的计算"按顺序串起来，`let x ← action` 取出计算结果，`return` 把纯值包装回去。
> - *你将学到*：`IO α` 到底是什么、Lean 为什么坚持"纯度隔离"；读写终端、文件、环境变量、随机数的最小可用 API；亲手写一个能玩的命令行猜数字游戏；用 lake 把代码构建成真正的可执行文件。
> - *预计阅读时间*：35 分钟（不含动手时间）

到现在为止，我们写过的每一个"程序"都活在 `#eval` 里：给它一个表达式，它还你一个值。很干净，但也很自闭——它不读你的键盘，不写你的磁盘，更不认识外面的世界。一个真正的程序要做这些事，而函数式语言偏偏立下过规矩：表达式求值不许有副作用。

这一章就是来解决这个正面冲突的。办法不是破例，而是一个相当优雅的花招：*把"要做的事情"本身变成一个值*。

# 8.1 IO 是什么
%%%
tag := "vol1-ch08-s1"
%%%



## 8.1.1 行动计划，不是动作本身
%%%
tag := "vol1-ch08-s2"
%%%



先看一个有点反直觉的实验：

```lean
def f : Nat :=
  let _plan := IO.println "你不会看到这句话"  -- 构造了一个打印计划
  42

#eval f  -- 42
```

输出只有 `42`。那行"你不会看到这句话"真的没有出现。`IO.println "…"` 在这里被执行了吗？没有——它只是被*构造*出来，像一个包裹一样塞进 `_plan` 里，然后原封不动地躺到了函数结束。

这就是理解 IO 的钥匙：`IO α` 类型的值不是动作，而是*一张行动计划*（或者说一张菜谱）。菜谱上写着"打印这句话、读一行输入、返回一个 `String`"，但菜谱不是菜。你可以把菜谱抄在便签上（`let` 绑定）、夹在别的菜谱里（作为参数传递）、甚至塞进抽屉永不做（上面这个例子）——厨房什么都不会发生。

你可能会举手：可我明明见过 `#eval IO.println "你好"` 打出字来呀？确实：

```lean
#eval IO.println "这句话才会真的出现"   -- 打印：这句话才会真的出现
#check IO.println "你好"               -- IO.println "你好" : IO Unit
```

这是 `#eval` 的一条特殊通道：当它发现你要"求值"的东西恰好是一张 IO 计划时，会好心地替你*执行*这张计划，再把结果告诉你。别把这条捷径误认为本质——本质是上面那个什么都没发生的例子：`IO Unit` 是个值，类型 `IO Unit` 的意思是"一张执行后会产出 `Unit` 的计划"，而不是"一个正在打印的东西"。

那正经程序里谁来执行计划？答案是：整个程序只有一张计划会被执行，就是 `main`：

```lean
def mainEx1 : IO Unit := IO.println "Hello, world!"
```

把这两行存进 `hello.lean`，在命令行里运行 `lean --run hello.lean`，屏幕上出现 `Hello, world!`。运行系统做的事很简单：找到 `main` 这张总计划，执行它。你在 `main` 里用 `do` 把一张张小张的计划粘成大的，粘的过程依然纯得像蒸馏水——直到运行系统按下"开始"按钮。

老规矩，交代比喻的失效点。菜谱抄两份，做出来还是一道菜；但一张 IO 计划被执行*两次*，副作用就发生两次——打印两行、写两遍文件。所以"计划是值"绝不意味着"计划是幂等的"。另外，菜谱没法拆开重组，IO 计划却可以：两张小计划可以串成一张大计划（这正是 `>>=` 和 `do` 干的事）。记住规则而不是记住比喻：*构造计划永远纯，执行计划才有效果；执行只发生在 `main`（或 `#eval` 的代客通道）里。*

这个设计有个立竿见影的好处，官方教程 *Functional Programming in Lean* 反复强调它：看类型就知道一个函数干不干净。返回 `Nat` 的函数不可能偷偷往你磁盘上写东西，因为类型系统里根本没有"顺手做点别的"这条缝。想有副作用？请把 `IO` 写在类型上，昭告天下。

## 8.1.2 main、← 与分层设计
%%%
tag := "vol1-ch08-s3"
%%%



`do` 块里只有两种绑定，分清它们就走完了一半的路：

- `let x ← action`：*执行*右边的计划，把结果绑给 `x`；
- `let x := expr`：纯粹求值右边的表达式，不碰世界。

上一章我们已经见过 `do` 到 `>>=` 的逐句翻译规则，它在 IO 里一字不改地适用——`do` 从来不是 IO 的专利，它是所有 Monad 的语法糖。回忆一下那个 `Option` 版本的小例子，它和 IO 用的是同一副骨架：

```lean
def firstThirdDo (xs : List α) : Option (α × α) := do
  let first ← xs[0]?
  let third ← xs[2]?
  return (first, third)

#eval firstThirdDo [1, 2, 3]    -- some (1, 3)
#eval firstThirdDo [1, 2]       -- none（链条自动短路）
```

有了 IO 之后，一个健康的程序长什么样？社区里流传的分层原则是：*核心业务逻辑保持纯，IO 只做薄薄的一层边缘*。纯的部分负责决策，IO 的部分只负责搬运字节。看一眼这种分层的最小形态：

```lean
-- 纯：决定说什么。好测、好推理、（下一卷里）好证明
def greet (name : String) : String := s!"你好，{name}！"

-- IO：负责把它送到屏幕。不含任何决策
def shout (s : String) : IO Unit := IO.println s.toUpper

def mainEx2 : IO Unit := do
  shout (greet "lean")
```

为什么要分得这么较真？因为纯函数是我们唯一能完全驯服的东西：同样的输入永远同样的输出，可以随便测、随便重构。而本章结尾你会发现，这种"纯度"不只是工程洁癖——到了第二卷，能被*证明*正确的恰恰也是纯的部分。现在种下的分层习惯，是那时收割的地基。

# 8.2 读写世界
%%%
tag := "vol1-ch08-s4"
%%%



## 8.2.1 最小可用 API
%%%
tag := "vol1-ch08-s5"
%%%



先和世界打个招呼。标准输入输出藏在 `IO.getStdin` / `IO.getStdout` 后面，拿到句柄之后就能读行、写行：

```lean
def mainEx3 : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn "你叫什么名字？"
  let input ← stdin.getLine
  -- getLine 会把行尾的换行符一起读进来，先剥掉空白
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"你好，{name}！"
```

`lean --run` 跑起来，输入"阿澈"，程序回你"你好，阿澈！"。注意第三行的 `←` 和第五行的 `:=`：读输入是动作，用 `←`；剥空白是纯字符串操作，用 `:=`。这个对照值得盯十秒钟。

文件读写走 `IO.FS` 命名空间，三个函数就够日常用了：

```lean
def mainEx4 : IO Unit := do
  -- 整体覆盖写入；文件不存在就创建
  IO.FS.writeFile "notes.txt" "第一行\n第二行\n第三行\n"
  -- 整个文件读成一个 String
  let content ← IO.FS.readFile "notes.txt"
  IO.println s!"文件共有 {content.length} 个字符"   -- 12，length 按字符计
  -- 按行读成 Array String，逐行处理
  let lines ← IO.FS.lines "notes.txt"
  for line in lines do
    IO.println s!"读到了：{line}"
```

环境变量呢？查一个可能不存在的东西，Lean 的答案是你已经熟悉的 `Option`：

```lean
def mainEx5 : IO Unit := do
  match ← IO.getEnv "HOME" with
  | some home => IO.println s!"你的主目录是 {home}"
  | none      => IO.println "没有设置 HOME"
```

`IO.getEnv` 的类型是 `String → IO (Option String)`：IO 是因为"环境"在程序之外，Option 是因为变量可能没设。两个"不确定"各归各位，谁也不挤占谁的地盘。

最后一块拼图是随机数：

```lean
def mainEx6 : IO Unit := do
  for _ in [0:5] do
    let n ← IO.rand 1 100   -- 闭区间 [1, 100] 内的伪随机整数
    IO.println n
```

停一下想个问题：随机数*为什么必须*是 IO？假设有个纯函数 `rand : Nat → Nat`，纯函数的规矩是同参必同果——`rand 42` 第一次是 7，第一万次还是 7。这样的"随机"只是个查表游戏。真正的随机性来自程序之外（时钟、系统熵源），所以它天生属于 IO。你看，纯度隔离不是刁难，它把"这玩意依赖外部世界"写进了类型里，逼出了诚实的设计。

## 8.2.2 动手做：猜数字游戏
%%%
tag := "vol1-ch08-s6"
%%%



零件齐了，组装本书第一卷的收官里程碑：一个能玩的猜数字游戏。规则经典款——程序想好一个 1 到 100 的数，你猜，它告诉你大了还是小了，7 次机会。先看完整代码，再拆开讲：

```lean
/-- 纯函数：比较猜测与答案，给出提示。核心决策不碰 IO。 -/
def judge (guess target : Nat) : String :=
  if guess < target then "小了！"
  else if guess > target then "大了！"
  else "中了！"

/-- 读一行输入，尝试解析成 Nat；解析失败返回 none -/
def readGuess : IO (Option Nat) := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  return (line.dropEndWhile Char.isWhitespace).toNat?

/-- 游戏主循环：剩 maxTries 次机会 -/
partial def loop (target maxTries : Nat) : IO Unit := do
  IO.println s!"还有 {maxTries} 次机会，请输入你的猜测："
  match ← readGuess with
  | none =>
    IO.println "这不是一个数字，请重来。"
    loop target maxTries
  | some guess =>
    IO.println (judge guess target)
    if guess == target then
      IO.println "恭喜，游戏结束！"
    else if maxTries == 1 then
      IO.println s!"机会用完，答案是 {target}。"
    else
      loop target (maxTries - 1)

def mainEx7 : IO Unit := do
  IO.println "我想好了一个 1 到 100 之间的数。"
  let target ← IO.rand 1 100
  loop target 7
```

存成 `guess.lean`，`lean --run guess.lean` 就能玩。一次真实的对局长这样（你的数字会不同，随机数不答应剧透）：

```
我想好了一个 1 到 100 之间的数。
还有 7 次机会，请输入你的猜测：
50
小了！
还有 6 次机会，请输入你的猜测：
75
大了！
还有 5 次机会，请输入你的猜测：
62
中了！
恭喜，游戏结束！
```

三个地方值得掰开看。第一，`judge` 是纯函数：给它两个数，它还你一句话。游戏里最值得测试、最值得（日后）证明的逻辑，恰好是与世界无关的这部分——分层原则在真实代码里的样子就是这样。

第二，`readGuess` 把"读一行"和"解析成数"打包成 `IO (Option Nat)`：读是 IO，解析可能失败是 Option，两种不确定性叠在一起，`match ← readGuess` 一行同时拆开两层。

第三，`loop` 前面那个陌生的 `partial` 关键字。回忆第 5 章：Lean 默认要求每个函数通过终止性检查。但这个循环的递归深度取决于用户什么时候猜对——终止性检查器再聪明也管不着键盘对面的人。`partial` 是我们对编译器坦白："这个函数可能不终止，我放弃它的终止性证明"。它在 IO 程序里很常见，代价要到第二卷才付：`partial` 函数不能出现在证明里，因为一个可能死循环的"证据"什么也证明不了。现在先记账上。

# 8.3 编译与运行
%%%
tag := "vol1-ch08-s7"
%%%



## 8.3.1 lake：从脚本到可执行文件
%%%
tag := "vol1-ch08-s8"
%%%



`lean --run` 是解释执行单个文件，适合写脚本和做实验。但真正的项目有组织、有依赖、要产出一个双击（好吧，命令行敲一下）就能跑的可执行文件——这是 lake 的活。lake 随 Lean 捆绑安装，地位相当于 Rust 的 Cargo。

新建一个项目试试：

```
lake new guess      # 默认 std 模板：库 + 可执行程序
cd guess
```

生成的骨架长这样（`lake new` 实测产物，去掉了 git 内部文件）：

```
guess/
├── lakefile.toml        # 构建配置：依赖与 target 声明
├── lean-toolchain       # 单行文本，钉住 Lean 版本
├── Main.lean            # 可执行程序入口
├── Guess.lean           # 库根模块，通常只有几行 import
├── Guess/
│   └── Basic.lean       # 库代码（模块 Guess.Basic）
└── .github/workflows/   # 帮你配好的 CI
```

打开 `lakefile.toml`，核心内容一目了然：

```
name = "guess"
defaultTargets = ["guess"]

[[lean_lib]]
name = "Guess"           # 库 target：可被其他项目引用

[[lean_exe]]
name = "guess"           # 可执行 target
root = "Main"            # 入口模块是 Main.lean
```

`[[lean_lib]]` 声明库，`[[lean_exe]]` 声明可执行程序，`root = "Main"` 告诉 lake：入口是 `Main.lean` 里的那个 `main`。std 模板两者兼有；如果只要可执行程序，`lake new guess exe` 会生成更瘦的骨架。

`lean-toolchain` 值得专门看一眼，它只有一行：

```
leanprover/lean4:v4.32.2
```

这是 elan 的调度令：你（或你的协作者）只要 `cd` 进这个项目，elan 就自动切换到指定的 Lean 版本，没装就先下载。*版本跟随项目走*，"在我机器上能跑"的悲剧从源头被掐掉了大半。本书所有示例都以 `leanprover/lean4:v4.32.2` 为准。

接下来把上一节的猜数字代码整个贴进 `Main.lean`（模板里原有的 `import Guess` 和示例 `main` 可以删掉），然后：

```
lake build        # 编译整个项目，产物在 .lake/build/
lake exe guess    # 构建并运行名为 guess 的可执行程序
```

`lake exe guess` 会在需要时先自动构建再运行，输出和你用 `lean --run` 看到的一模一样——但这一次，`.lake/build/bin/` 下躺着一个不依赖 Lean、可以拷给别人的原生可执行文件。从 `#eval 1 + 1` 到一个真实程序，这条路我们走了八章。

# 动手试试
%%%
tag := "vol1-ch08-s9"
%%%



1. *（模仿）* 扩展 8.2.1 的问候程序：问完名字再问年龄，回复"明年你 X 岁"。提示：`String.toNat? : String → Option Nat` 可以把字符串解析成数，用 `match` 处理解析失败的情况。
2. *（文件操作）* 写一个程序读取 `notes.txt`，输出总行数和最长一行的字符数。提示：`IO.FS.lines` 返回 `Array String`，数组有 `.size`，`Array` 可以 `.map String.length` 之后用 `.max?` 找最大值。
3. *（破坏式）* 把问候程序里的 `let input ← stdin.getLine` 改成 `let input := stdin.getLine`，重新编译。你会看到 `failed to synthesize instance ToString (IO String)`。别急着改回去——逐词读它：`input` 现在绑的是什么类型？错误为什么提到 `ToString` 这个类型类？把这条错误信息讲清楚，你就真正理解了 `←`。
4. *（创造）* 给猜数字游戏加"温度计"功能：猜错时，如果与答案相差不超过 5，额外提示"很接近！"。要求 `judge` 依然是纯函数。思路见下方参考解答。

# 参考解答（练习 4）
%%%
tag := "vol1-ch08-s10"
%%%



```lean
def judge_v1 (guess target : Nat) : String :=
  if guess < target then
    if target - guess ≤ 5 then "小了！但很接近！" else "小了！"
  else if guess > target then
    if guess - target ≤ 5 then "大了！但很接近！" else "大了！"
  else "中了！"
```

`judge` 的签名和行为结构完全不变，`loop` 一行都不用动——这就是把决策留在纯函数里的红利：改规则不用碰 IO。

# 本章小结
%%%
tag := "vol1-ch08-s11"
%%%



- `IO α` 是*行动计划*，不是动作本身；构造计划永远没有副作用，执行只发生在 `main`（以及 `#eval` 的代客通道）里。
- `let x ← action` 执行计划取结果，`let x := expr` 只做纯求值；`do` 是所有 Monad 通用的语法糖，不是 IO 专利。
- 分层设计：决策逻辑保持纯，IO 只做搬运字节的薄边缘。纯函数才能被测试、被推理、被证明。
- 最小 API：`IO.getStdin`/`IO.getStdout`、`IO.FS.writeFile`/`readFile`/`lines`、`IO.getEnv`（返回 Option）、`IO.rand`。
- `lean --run` 跑单文件脚本；真实项目用 `lake new` 搭骨架、`lake build` 构建、`lake exe` 运行，版本由 `lean-toolchain` 钉住。

# 下一站
%%%
tag := "vol1-ch08-s12"
%%%



程序会跑了。但请诚实地回答一个问题：你的 `judge` 对*所有*可能的输入都正确吗？测试只能抽样试几个数，而我们想要的是"任意 `guess` 和 `target`，提示都符合规则"这样的全称保证。抽样与全称之间隔着一条鸿沟，填平它的工具叫证明。下一章进入第二卷，从"命题即类型"开始——你会发现，写证明和写程序，在 Lean 里是同一件事。

```lean
end ChVol1Ch08
```
