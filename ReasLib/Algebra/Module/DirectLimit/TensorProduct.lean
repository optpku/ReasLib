/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit

/-!
# Tensor products and direct limits of modules

Over a commutative semiring `R`, tensoring on the left by a fixed module `M`
commutes with direct limits. For a system of modules `G i` with transition maps `f`,
`Module.DirectLimit.tensorProductRight` identifies the direct limit of `M ⊗[R] G i`
with `M ⊗[R] DirectLimit G f`. The transition maps on the tensor products are obtained
by tensoring the maps of the original system on the left by `M`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w z

namespace Module.DirectLimit

/-- Tensoring a directed module colimit on the left is equivalent to the colimit of the
corresponding tensor products, with the transition maps induced by left tensoring. -/
noncomputable def tensorProductRight
    {R : Type u} [CommSemiring R]
    {ι : Type v} [DecidableEq ι] [Preorder ι]
    {G : ι → Type w} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j)
    (M : Type z) [AddCommMonoid M] [Module R M] :
    DirectLimit (fun i ↦ M ⊗[R] G i) (fun i j h ↦ LinearMap.lTensor M (f i j h)) ≃ₗ[R]
      M ⊗[R] DirectLimit G f :=
  (TensorProduct.directLimitRight f M).symm

end Module.DirectLimit
