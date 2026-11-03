/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Tensor

/-!
# Tensor Products of Extended Ideals

This leaf owns the canonical map from an ideal tensor product to the tensor
product of its extension along an algebra map.  It is independent of flatness
and quotient presentations, so it can be used by base-change, localization,
and fiber arguments directly.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Ideal.Map

variable {R : Type u} [CommSemiring R]
variable {S : Type v} [CommSemiring S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module S M] [Module R M] [IsScalarTower R S M]

end Ideal.Map
