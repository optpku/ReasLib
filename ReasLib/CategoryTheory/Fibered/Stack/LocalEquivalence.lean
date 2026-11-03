/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence criterion for cartesian functors between stacks

This module owns the universe-polymorphic form of the fully faithful local equivalence
criterion.  Bundled stack categories expose only specializations of this statement.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

namespace CartesianBasedFunctor

end CartesianBasedFunctor

end CategoryTheory
