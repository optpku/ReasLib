/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor-product maps

This leaf collects reusable inverse and surjectivity criteria for changing one
factor of an algebra tensor product. It complements Mathlib's `rTensor`,
`productMap`, and `map_comp` API without fixing a presentation or a source
chapter.

@stack 05N8
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w x

namespace Algebra.TensorProduct

variable {R : Type u} {B : Type v} {C : Type w} {T : Type x}
variable [CommSemiring R] [CommSemiring B] [CommSemiring C] [CommSemiring T]
variable [Algebra R B] [Algebra R C] [Algebra R T]

end Algebra.TensorProduct
