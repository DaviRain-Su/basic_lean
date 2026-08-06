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

#doc (Manual) "第2章 从零跑起来：环境安装与第一个程序" =>

%%%
tag := "ch-02"
file := "ch-02"
%%%

```lean
namespace ChVol0Ch02
```

> *本章地图*
> - *前置章节*：第 1 章。如果你跳过了它，只需要知道一件事：Lean 既是一门正经的函数式编程语言，也是一个定理证明助理，本章先把"编程语言"这一面跑起来。
> - *你将学到什么*：三种安装方式怎么选；写出并运行你的第一个 Lean 程序；把 `#eval` 当成贴身计算器；看懂编辑器的反馈（Infoview、类型信息、错误信息）。
> - *预计阅读时间*：30 分钟（含动手时间，装环境另计）。

学一门新语言，劝退率最高的时刻往往不是任何语法难点，而是第一行代码跑不起来之前的半小时。这一章的任务很朴素：不管你用哪台电脑、哪种习惯，半小时内让屏幕上出现 Lean 对你说的第一句"你好"。然后我们再花点时间，学会一件比"跑起来"更重要的事——听懂 Lean 在跟你说什么。

# 2.1 安装三选一
%%%
tag := "vol0-ch02-s1"
%%%



Lean 有三条入门路线，没有高下之分，只有合不合适。先看完三条再动手，可能比随便挑一条更省时间。

## 2.1.1 最省心：VS Code + Lean 4 扩展 + elan
%%%
tag := "vol0-ch02-s2"
%%%



这是官方推荐路径，也是本书默认假设的环境。流程只有三步：

1. 安装 VS Code（如果你还没有的话）；
2. 在扩展市场搜索并安装官方扩展 *Lean 4*，发布者是 `leanprover`，扩展标识是 `leanprover.lean4`；
3. 扩展装好后会自动弹出 *Lean 4 Setup Guide*，引导你安装 elan（Lean 的版本管理器）和当前工具链，一路点下去即可。

装完怎么验证？新建一个文件 `test.lean`，输入：

```lean
#eval 1 + 1
```

把鼠标悬停在 `#eval` 上，看到浮出 `2`，就说明一切就绪。这个 `#eval` 我们马上会细讲，现在它只是你的"安装成功"指示灯。

几个常见坑，提前给你排掉：

- *扩展装错了*。命令行安装时如果漏掉扩展标识，`code --install-extension leanprover.lean4` 写成了别的形式，可能什么都不装还不报警。认准 `leanprover.lean4`。
- *装完找不到命令*。手动装过 elan 的话，可能需要 `source $HOME/.elan/env` 或重开终端，`lean` 命令才会出现在 PATH 里。
- *"我装的 Lean 和书里的不一样"*。这不是你的错，Lean 保持月度发版，语言细节会变。解决办法是 2.1.3 要讲的 `lean-toolchain` 文件——本书所有代码都在 `leanprover/lean4:v4.32.2` 下逐条编译验证过。

## 2.1.2 零安装：浏览器里的 Lean Web Playground
%%%
tag := "vol0-ch02-s3"
%%%



如果你现在的状态是"我先看看这玩意儿值不值得装"，那就别装。打开浏览器访问 *live.lean-lang.org*，这是官方维护的在线环境，打开就能写代码，甚至可以 `import Mathlib` 加载那个著名的数学库（首次加载要等一会儿）。

缺点也要说清楚：服务器会话几分钟后会重置，代码虽然保存在浏览器本地、刷新不丢，但想长期保存还得复制回自己的编辑器。所以它适合"先尝后买"，不适合当主力环境。

本书接下来的所有代码，你都可以先贴在 Playground 里跑通，再决定要不要装本地环境。

## 2.1.3 命令行玩家：elan、lake 与 lean-toolchain
%%%
tag := "vol0-ch02-s4"
%%%



如果你习惯住在终端里，或者要给服务器装 Lean，手动路径也不复杂。Linux / macOS 一行命令装 elan（Windows 用户改用 `elan-init.ps1` 脚本）：

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

这里出现了三个概念，值得停下来认清它们，因为以后每天都会打交道：

- *elan*：Lean 的版本管理器。写过 Rust 的读者可以把它当成 rustup，写 JavaScript 的可以当成 nvm——同一个东西，管的是 Lean。
- *lake*：随 Lean 捆绑的官方构建系统和包管理器，地位相当于 Cargo。
- *lean-toolchain*：项目根目录下的一个单行纯文本文件，内容长这样：

```
leanprover/lean4:v4.32.2
```

这三者配合的方式是 elan 最聪明的设计：*你走进一个项目目录，elan 就读取它的 `lean-toolchain`，自动下载并切换到项目指定的 Lean 版本*。换句话说，版本不是跟机器走的，是跟项目走的。你从网上克隆一个别人的 Lean 项目，elan 会自动帮你装上它钉住的那个版本——"在我机器上能跑"这句话在 Lean 世界里几乎是字面意义成立的。这个比喻的失效之处是：elan 不会自动帮你装项目依赖的库，那是 lake 的活。

用 lake 创建一个新项目：

```
lake new myproject        # 默认 std 模板：库 + 可执行程序
lake new myapp exe        # 只要可执行程序
lake new mylib lib        # 只要库
lake new myproofs math    # 预配置 Mathlib 依赖的模板
```

生成的目录里有 `lakefile.toml`（构建配置）、`lean-toolchain`（钉住版本）、`Main.lean`（程序入口）。然后两条命令构建并运行：

```
lake build
lake exe myproject
```

本书大部分章节你只需要一个孤零零的 `.lean` 文件，`lake` 项目到真正写大程序时（第 20 章）再回来细说。现在你只要知道：`lake new` 模板有 `std`、`exe`、`lib`、`math` 四种，够用很多年了。

# 2.2 第一个程序
%%%
tag := "vol0-ch02-s5"
%%%



## 2.2.1 Hello World：从 `#eval "你好"` 到 `def main : IO Unit`
%%%
tag := "vol0-ch02-s6"
%%%



环境装好了，按照惯例，我们要让 Lean 跟世界打个招呼。但在 Lean 里，这件事有两种做法，理解它们的区别是你理解 Lean 的第一课。

第一种，用 `#eval`：

```lean
#eval "你好"
```

在 VS Code 里悬停，或者命令行跑 `lean test.lean`，你会看到输出：

```
"你好"
```

注意那个引号——`#eval` 打印的是值的"表示形式"，字符串的表示形式自带引号。这不是程序"运行"出了文字，而是 Lean 在编译时帮你算了一下这个表达式的值，然后把结果贴出来给你看。

第二种，写一个真正的程序入口。新建 `hello.lean`：

```lean
def mainEx1 : IO Unit := do
  IO.println "你好，Lean！"
  IO.println "这是我写的第一个 Lean 程序。"
```

命令行用 `lean --run hello.lean` 运行它（在 lake 项目里则是 `lake exe 项目名`），输出：

```
你好，Lean！
这是我写的第一个 Lean 程序。
```

逐行拆解一下。`def main : IO Unit` 定义了一个叫 `main` 的东西，类型是 `IO Unit`——先给一个诚实的比喻：`IO` 值不是动作本身，而是一张*行动计划*。`main` 这张计划写着"打印第一行，然后打印第二行"；`Unit` 表示计划执行完没有带回什么有价值的结果（类似其他语言里的 `void`）。`do` 之后缩进的每一行是计划里的一步。这个比喻会在第 8 章变得严谨，现在它只有一个失效点你要知道：计划在没有被执行之前，什么都不发生——这也是为什么 `#eval` 适合看"值"，而真正的输入输出要走 `main`。

## 2.2.2 `#eval` 是你的贴身计算器：边写边看的反馈循环
%%%
tag := "vol0-ch02-s7"
%%%



很多语言的学习曲线里有一个隐形的敌人：反馈太慢。写代码、保存、编译、运行、看输出，一圈下来几十秒。Lean 的 `#eval` 把这个循环压缩到"敲完即看"——你可以在一个文件里堆任意多个 `#eval`，它们互不干扰，各算各的：

```lean
#eval 2 + 3 * 4          -- 14（乘法优先，没有惊喜）
#eval (7 - 3) * (5 + 1)  -- 24
#eval 2^10               -- 1024

#eval "你好，" ++ "Lean!"        -- "你好，Lean!"（++ 是字符串拼接）
#eval String.length "Lean漫游指南" -- 8

#eval [1, 2, 3, 4, 5].map (· * 10)  -- [10, 20, 30, 40, 50]
```

每一行后面的 `--` 是注释，我写的是在本机 Lean 4.32.2 上跑出来的真实输出。

有两个地方值得停顿一下。第一，`String.length "Lean漫游指南"` 的结果是 8 而不是 16——它数的是字符个数，不是 UTF-8 字节数。第二，最后一行里的 `[1, 2, 3, 4, 5].map (· * 10)` 你可能没见过：`map` 是"对列表里每个元素做同一个变换"，`· * 10` 是一种极简的匿名函数写法。现在不用懂，照抄着玩就行，第 3 章我们会从头建起这些概念。

我建议你现在就打开一个文件，把上面几行敲进去，然后随便改：把 `2^10` 改成 `2^100`，把字符串换成你的名字。这种"改一下、立刻看结果"的手感，是接下来整本书的学习方式——我们几乎不靠"读完再练"，而是靠"边试边懂"。

# 2.3 看懂编辑器在说什么
%%%
tag := "vol0-ch02-s8"
%%%



## 2.3.1 Infoview 面板：目标状态、类型信息、错误信息的读法
%%%
tag := "vol0-ch02-s9"
%%%



在 VS Code 里写 Lean，屏幕右侧有一个叫 *Infoview* 的面板（快捷键 Ctrl/Cmd + Shift + Enter 开关）。第一次见的读者常把它当成"又一个输出窗口"然后忽略掉，这是巨大的浪费。

给没装 VS Code 的读者一个类比：把 Infoview 想成一个*永远开着的控制台*，但它显示的不是程序运行结果，而是"你光标所在位置的现场情况"。光标挪到哪一行，它就实时切换到哪一行的信息。它主要告诉你三类事：

1. *类型信息*：光标停在一个表达式上，它告诉你这个表达式是什么类型；
2. *目标状态*：写证明时（后面的事），它列出你当前手头的假设和要证的目标；
3. *错误信息*：代码有问题时，完整错误文本显示在这里。

想在命令行获得类似的信息？`#check` 命令就是干这个的，它的输出和 Infoview 里看到的类型信息一致：

```lean
#check 1 + 1    -- 1 + 1 : Nat
#check "你好"   -- "你好" : String

def double (n : Nat) : Nat := n * 2

#check double   -- double (n : Nat) : Nat
#eval double 21 -- 42
```

读法很直白：冒号读作"的类型是"。`1 + 1 : Nat` 就是"1 + 1 的类型是 Nat（自然数）"；`double (n : Nat) : Nat` 就是"double 是一个吃 Nat、吐 Nat 的函数"。

再剧透一眼未来。把光标放进下面这段代码里，Infoview 会显示 `⊢ 1 + 1 = 2`：

```lean
example : 1 + 1 = 2 := by
  rfl
```

那个 `⊢` 符号右边叫*目标*（goal），是你"欠 Lean 的证明"；左边（现在是空的）是你手头已有的*假设*（hypothesis）。从第 9 章开始，你盯着 Infoview 看这个面板的时间会超过看代码本身。现在只需要混个脸熟。

## 2.3.2 动手试试：故意写错 3 个地方
%%%
tag := "vol0-ch02-s10"
%%%



读错误信息是 Lean 玩家的核心生存技能，而最好的训练方法是主动犯错。下面三个练习，每个都先让你亲手把代码写错，再对照真实报错逐句解读（报错文本抄录自本机 Lean 4.32.2 的实际输出）。后面再加两个创造题换换脑子。

*练习 1（破坏式：类型不匹配）*。把下面的代码敲进文件，故意写错最后一行——给 `double` 喂一个字符串：

```
def double (n : Nat) : Nat := n * 2
#eval double "你好"
```

Lean 报错：

```
error: Application type mismatch: The argument
  "你好"
has type
  String
but is expected to have type
  Nat
in the application
  double "你好"
```

来逐句读：参数 `"你好"` 的类型是 `String`，但这个位置期望 `Nat`。Lean 的错误信息出了名的"啰嗦"，但啰嗦得诚实——它把"实际类型"和"期望类型"并排摆给你。以后看到 `type mismatch`，先找这两个类型，再看是哪个表达式站错了位置。

*练习 2（破坏式：未定义标识符）*。新开一个文件，只写一行：

```
#eval answer + 1
```

报错：

```
error(lean.unknownIdentifier): Unknown identifier `answer`
```

`answer` 从未被定义过，Lean 不知道它是谁。这类错误在日常写代码中的真身通常是：拼写错误、忘了定义、或者忘了 `import` 提供它的模块。

*练习 3（破坏式：括号没关上）*。写：

```
#eval (1 + 2
```

报错：

```
error: unexpected end of input; expected ')', ',' or ':'
```

文件突然结束了，但解析器还在等一个 `)`。括号类错误的提示位置有时指向文件末尾而非真正的缺口——如果报错行号看起来很无辜，往上找没关上的括号。

*练习 4（创造）*。用 `#eval` 回答：一年有多少小时？顺便用 `++` 拼一句有你名字的自我介绍。

*练习 5（创造）*。改造 2.2.1 的 `main`，让它打印三行任意内容，用 `lean --run` 或在 Playground 里跑起来。

# 参考解答
%%%
tag := "vol0-ch02-s11"
%%%



练习 1 到 3 的答案就是"亲手复现错误并读一遍报错"，正文已给出 4.32.2 下的真实报错文本；如果你的版本不同导致措辞略有出入，属于正常现象。

练习 4：

```lean
#eval 365 * 24              -- 8760
#eval "我是" ++ "某位读者"    -- "我是某位读者"
```

练习 5：

```lean
def mainEx2 : IO Unit := do
  IO.println "第一行"
  IO.println "第二行"
  IO.println "第三行"
```


# 本章小结
%%%
tag := "vol0-ch02-s12"
%%%



- 安装三选一：VS Code + `leanprover.lean4` 扩展（官方推荐）、live.lean-lang.org（零安装尝鲜）、命令行手动装 elan（终端玩家）。
- elan 按项目根目录的 `lean-toolchain` 文件（单行，如 `leanprover/lean4:v4.32.2`）自动切换版本，版本跟项目走；本书代码锚定 v4.32.2。
- `#eval` 是编译期贴身计算器，`def main : IO Unit` 是真正的程序入口；前者看值，后者执行行动计划。
- Infoview 是"光标位置的现场直播"：类型信息、目标状态、错误信息都在那里。
- 错误信息不是失败的标志，是 Lean 在跟你说话；`type mismatch` 看两个类型，`Unknown identifier` 查拼写与定义。

# 下一站
%%%
tag := "vol0-ch02-s13"
%%%



环境就绪，计算器也玩过了。第 3 章我们正式开始函数式编程：值、函数与类型——你会知道 `Nat` 和 `String` 背后那套类型系统到底在管什么，以及为什么 Lean 的类型比你用过的多数语言都"多管闲事"（而且管得很有道理）。等不及想证明点什么的读者，可以直接翻第 9 章开头瞄一眼命题即类型，再回来也不迟。

```lean
end ChVol0Ch02
```
