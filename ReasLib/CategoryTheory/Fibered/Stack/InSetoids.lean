/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.CategoryTheory.Fibered.InSetoids
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stacks in setoids and stacks in sets

A stack in setoids stores the stack condition together with the intrinsic
fibered-in-setoids condition. A stack in sets instead stores the stack condition together with
the stronger discrete-fibration condition. Their stack-in-groupoids views are derived, avoiding
duplicated superclass paths.

## Main declarations

* `CategoryTheory.IsStack.InSetoids` — stack in groupoids with thin-groupoid fibers.
* `CategoryTheory.IsStack.InSets` — stack in groupoids with discrete fibers.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]
variable (J : GrothendieckTopology C) (p : S ⥤ C)

section

end

section

end

end CategoryTheory
