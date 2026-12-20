/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Readouts for the relative diagonal

This leaf contains the object, morphism, comparison-map, and projection-isomorphism computations
for `CategoricalPullback.diagonal`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory.Limits.CategoricalPullback.diagonal

universe vC vD uC uD

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- The first projection of `Δₚ H` is canonically the identity functor. -/
def fstIso (H : C ⥤ D) : Δₚ H ⋙ π₁ H H ≅ 𝟭 C := Iso.refl _

/-- The second projection of `Δₚ H` is canonically the identity functor. -/
def sndIso (H : C ⥤ D) : Δₚ H ⋙ π₂ H H ≅ 𝟭 C := Iso.refl _

end CategoryTheory.Limits.CategoricalPullback.diagonal
