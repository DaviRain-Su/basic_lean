/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import TextbookTemplate.Meta.Lean
import TextbookTemplate.Papers

import TextbookTemplate.Preface
import TextbookTemplate.Vol0.Ch01
import TextbookTemplate.Vol0.Ch02
import TextbookTemplate.Vol1.Ch03
import TextbookTemplate.Vol1.Ch04
import TextbookTemplate.Vol1.Ch05
import TextbookTemplate.Vol1.Ch06
import TextbookTemplate.Vol1.Ch07
import TextbookTemplate.Vol1.Ch08
import TextbookTemplate.Vol2.Ch09
import TextbookTemplate.Vol2.Ch10
import TextbookTemplate.Vol2.Ch11
import TextbookTemplate.Vol2.Ch12
import TextbookTemplate.Vol2.Ch13
import TextbookTemplate.Vol3.Ch14
import TextbookTemplate.Vol3.Ch15
import TextbookTemplate.Vol3.Ch16
import TextbookTemplate.Vol3.Ch17
import TextbookTemplate.Vol3.Ch18
import TextbookTemplate.Vol4.Ch19
import TextbookTemplate.Vol4.Ch20

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open TextbookTemplate

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "写给程序员的 Lean 4" =>

%%%
authors := ["Lean Tutorial Authors"]
%%%

这是一本写给普通程序员的 Lean 4 入门书。全书基于 Lean 4.32，用 Verso 构建；正文由教程原稿迁入，示例代码在构建时由 Lean elaborator 校验。

{include 1 TextbookTemplate.Preface}
{include 1 TextbookTemplate.Vol0.Ch01}
{include 1 TextbookTemplate.Vol0.Ch02}
{include 1 TextbookTemplate.Vol1.Ch03}
{include 1 TextbookTemplate.Vol1.Ch04}
{include 1 TextbookTemplate.Vol1.Ch05}
{include 1 TextbookTemplate.Vol1.Ch06}
{include 1 TextbookTemplate.Vol1.Ch07}
{include 1 TextbookTemplate.Vol1.Ch08}
{include 1 TextbookTemplate.Vol2.Ch09}
{include 1 TextbookTemplate.Vol2.Ch10}
{include 1 TextbookTemplate.Vol2.Ch11}
{include 1 TextbookTemplate.Vol2.Ch12}
{include 1 TextbookTemplate.Vol2.Ch13}
{include 1 TextbookTemplate.Vol3.Ch14}
{include 1 TextbookTemplate.Vol3.Ch15}
{include 1 TextbookTemplate.Vol3.Ch16}
{include 1 TextbookTemplate.Vol3.Ch17}
{include 1 TextbookTemplate.Vol3.Ch18}
{include 1 TextbookTemplate.Vol4.Ch19}
{include 1 TextbookTemplate.Vol4.Ch20}
