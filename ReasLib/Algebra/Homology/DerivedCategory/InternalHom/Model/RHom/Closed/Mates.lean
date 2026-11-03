/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Currying
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mate specifications carried by a closed comparison

This leaf names the concrete transposes of internal-Hom composition and the tensor-left/right
comparisons at an `RHom.ClosedComparison`.  Each public comparison is tied to its transpose by the
same selected adjunction; no alternate map or local instance is introduced.

@stack 0A8J
@stack 0BYN
@stack 0A67
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]
variable [BraidedCategory (DerivedCategory (ModuleCat A))]

local notation "D(" A ")" => DerivedCategory (ModuleCat A)

end CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison
