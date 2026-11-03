/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.Torsion.Characterizations

/-!
# Definition 15.22.1

The reusable characterizations are owned by `Submodule` and `Module`; this chapter entry fixes the
three source specializations and their universe-polymorphic types.

@stack 0536
-/

@[expose] public section

universe u v

/- @stack 0536 -/

/- @stack 0536 -/

/- @stack 0536 -/

#check @Submodule.torsion
#check @Module.IsTorsionFree
#check @Module.IsTorsion
