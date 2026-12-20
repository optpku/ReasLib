/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and constant module sheaves

For a finitely presented module `Q`, tensoring sections of a constant module
sheaf by `Q` is again a sheaf and agrees canonically with the constant sheaf
of the tensor product.  The comparison map is exposed before its isomorphism
property so downstream code can use its defining universal map.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {R : Type w} [CommRing R]

namespace ConstantSheaf

/-- The presheaf `U ↦ M̲(U) ⊗[R] Q` obtained by tensoring the sections of a
constant module sheaf by a fixed module. -/
abbrev tensorSections
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) : Cᵒᵖ ⥤ ModuleCat.{w} R :=
  ((constantSheaf J (ModuleCat.{w} R)).obj M).obj ⋙ tensorRight Q

/-- The canonical presheaf comparison from the constant presheaf on `M ⊗ Q`
to `U ↦ M̲(U) ⊗ Q`. -/
abbrev tensorComparisonNatTrans
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) :
    (Functor.const Cᵒᵖ).obj (M ⊗ Q) ⟶ tensorSections J M Q :=
  (Functor.constComp Cᵒᵖ M (tensorRight Q)).inv ≫
    Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj M)) (tensorRight Q)

end ConstantSheaf

end CategoryTheory
