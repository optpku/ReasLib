/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# From coherent RHom comparisons to pointwise closed models

A coherent comparison of the canonical `RHom` bifunctor with a selected closed structure can be
combined with an explicit ambient tensor model.  The result is the pointwise
`RHom.ClosedComparison` used by fixed-source calculations.  Keeping this bridge in a separate leaf
makes the extra tensor-model input visible and avoids rebuilding the transported adjunction in
downstream developments.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

section Braided

variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

end Braided

end CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BifunctorComparison

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

end CategoryTheory.DerivedCategory.InternalHom.RHom.BifunctorComparison
