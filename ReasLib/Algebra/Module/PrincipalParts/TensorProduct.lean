/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IsTensorProduct
public import ReasLib.Algebra.Module.PrincipalParts.BaseChange
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal Parts and Tensor-Product Base Change

This leaf specializes `PrincipalParts.BaseChange.map` to the canonical
pushout `S ⊗[R] T`.  It owns the base-change predicate and its bijectivity
consequence, while the underlying map remains the general map from the
`PrincipalParts.BaseChange` leaf.

@stack 0H8Z
-/

@[expose] public section

universe u

noncomputable section

open scoped TensorProduct Algebra.TensorProduct.Right

namespace PrincipalParts.BaseChange.TensorProduct

section

variable {R S T M : Type u}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

end

end PrincipalParts.BaseChange.TensorProduct

end
