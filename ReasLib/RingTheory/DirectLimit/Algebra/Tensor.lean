/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Base
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products over fixed-base direct limits

This leaf gives the canonical maps from tensor products over individual stages
to the tensor product over the direct limit of a system of commutative
algebras.  The maps are defined through `Ring.DirectLimit.ofAlgHom`, so no
stage-dependent algebra structure is installed globally.

@stack 05LI
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y z

noncomputable section

namespace Ring.DirectLimit

variable {A : Type u} [CommRing A]
variable {I : Type v} [Preorder I] [Nonempty I]
variable (R : I → Type w) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
variable (f : ∀ i j, i ≤ j → R i →ₐ[A] R j)

local notation "ρ" => fun i j h ↦ (f i j h : R i →+* R j)

end Ring.DirectLimit
