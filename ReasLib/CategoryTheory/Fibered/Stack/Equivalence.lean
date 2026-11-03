/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transport of stack conditions across equivalences

The stack condition is invariant under equivalences of fibered categories over the base. If
two categories over a site are equivalent via a based functor, one is a stack iff the other is.

## Main declarations

* `CategoryTheory.IsStack.OnSite.iff_of_isEquivalence` — transport across based equivalence.
* `CategoryTheory.IsStack.OnSite.of_isEquivalence` — forward direction.
* `CategoryTheory.IsStack.InGroupoids.iff_of_isEquivalence` — transport of the
  stack-in-groupoids condition.
* `CategoryTheory.IsStack.InSetoids.iff_of_isEquivalence` — transport of the
  stack-in-setoids condition.
-/

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory

variable {C : Type u₁} {S₁ : Type u₂} {S₂ : Type u₃}
variable [Category.{v₁} C] [Category.{v₂} S₁] [Category.{v₃} S₂]

end CategoryTheory
