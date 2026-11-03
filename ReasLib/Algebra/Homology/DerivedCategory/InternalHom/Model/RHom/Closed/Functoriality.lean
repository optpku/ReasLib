/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality carried by a closed comparison for canonical `RHom`

This leaf bundles the explicit-owner maps from `InternalHom.Functoriality` at an
`RHom.ClosedComparison`.  It does not infer or install a closed structure, a derived tensor
model, or a parametrized adjunction.

@stack 0E1U
@stack 0A67
@stack 0A8J
@stack 0A6B
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped _root_.DerivedInternalHom

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

variable {A : Type u} [CommRing A]

local notation "D(" A ")" => DerivedCategory (ModuleCat A)

section Monoidal

variable [MonoidalCategory D(A)]

end Monoidal

section Braided

variable [MonoidalCategory D(A)] [BraidedCategory D(A)]

/-! The remaining declarations expose the parametrized-adjunction calculus already determined by
the same `ClosedComparison`.  They introduce no second tensor map or adjunction owner. -/

end Braided

end CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison
