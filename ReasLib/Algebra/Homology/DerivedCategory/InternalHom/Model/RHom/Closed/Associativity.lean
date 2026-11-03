/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Functoriality
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Associativity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-tensor associativity carried by a closed comparison

This leaf specializes the model-parametrized associativity owner
`DerivedTensor.Right.tensorAssoc` to an `RHom.ClosedComparison`.  It does not choose a monoidal
structure or a derived-tensor model.

@stack 0BYJ
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

variable {A : Type u} [CommRing A]

local notation "D(" A ")" => DerivedCategory (ModuleCat A)

section Monoidal

variable [MonoidalCategory D(A)]

end Monoidal

section Braided

variable [MonoidalCategory D(A)] [BraidedCategory D(A)]

end Braided

end CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison
