/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.LeftIdentity.Equivalence

/-!
# Computations for the left-identity categorical-pullback equivalence

Object, morphism, and unit/counit formulas for `LeftIdentity.equivalence`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory.Limits.CategoricalPullback.LeftIdentity

universe vB vC uB uC

variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable (G : B ⥤ C)

namespace inverse

end inverse

namespace equivalence

end equivalence

end CategoryTheory.Limits.CategoricalPullback.LeftIdentity
