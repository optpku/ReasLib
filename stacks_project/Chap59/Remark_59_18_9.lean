/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.FixedTarget
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe w v u

/- Remark 59.18.9: all preceding statements concern presheaves, and the common
   fixed-target Čech construction below requires no Grothendieck topology. -/

