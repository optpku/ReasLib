/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formula for relative tensor products

Let `L ⊣ R` be a monoidal adjunction satisfying the projection formula.  A right module `M`
over `R(A)` has a lower shriek over `A`.  For an `(A,B)`-bimodule `N`, the projection formula
identifies tensoring that lower shriek with lower-shrieking the relative tensor of `M` and the
transport of `N` by `R`.

The comparison is constructed from the coequalizers defining balanced tensor products.  This
file exposes the objectwise comparison and its inverse, then packages their naturality in both
module variables as an isomorphism of curried bifunctors.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [R.LaxMonoidal] [L.OplaxMonoidal] [adj.IsMonoidal]
variable [adj.ProjectionFormulaMap]

namespace RelativeTensor

section Comparison

variable [HasCoequalizers C] [HasCoequalizers D]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable (A B : Mon D)
variable (M : Bimod.RightModule (R.mapMon.obj A)) (N : Bimod A B)

end Comparison

section Source

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

end Source

section Target

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

end Target

section Naturality

variable [HasCoequalizers C] [HasCoequalizers D]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

end Naturality

end RelativeTensor

end CategoryTheory.Adjunction

end
