/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.BaseChange.Finite

/-!
# Finitely presented module descent along direct-limit base change

This leaf contains the descent consequences controlled by finite presentation.
It builds on the arbitrary-map transport and finite-module descent leaves.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

noncomputable section

namespace Ring.DirectLimit

variable {A : Type u} [CommRing A]
variable {I : Type v} [Preorder I] [Nonempty I]
variable {R : I → Type w} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
variable (f : ∀ i j, i ≤ j → R i →ₐ[A] R j)
variable [IsDirectedOrder I]
variable [DirectedSystem R (fun i j h ↦ (f i j h : R i →+* R j))]

namespace BaseChange.FinitePresentation

end BaseChange.FinitePresentation

end Ring.DirectLimit
