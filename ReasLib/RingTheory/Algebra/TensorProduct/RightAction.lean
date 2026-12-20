/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Tactic.ScopedNS

@[expose] public section

/-!
# Right-factor actions on algebra tensor products

Let a monoid `G` act by `S`-algebra endomorphisms on the right factor `B` of
`A ⊗[S] B`.  This file transports that action to the
tensor product.  The choice is deliberately scoped: a tensor product can carry
different actions from its two factors, so consumers select this one with
`open scoped Algebra.TensorProduct.RightAction`.
@stack 0BRG
-/

open scoped TensorProduct

universe u v w x

namespace Algebra.TensorProduct.RightAction

variable {S : Type u} {A : Type v} {B : Type w} {G : Type x}
variable [CommSemiring S] [Semiring A] [Semiring B]
variable [Algebra S A] [Algebra S B]
variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G S B]

/-- The tensor-product algebra endomorphism induced by the action on the right factor. -/
@[stacks 0BRG "right-factor tensor algebra endomorphism"]
noncomputable def algHom (g : G) : A ⊗[S] B →ₐ[S] A ⊗[S] B :=
  Algebra.TensorProduct.lTensor (R := S) (S := S) A
    (MulSemiringAction.toAlgHom S B g)

-- Proof strategy: apply `Algebra.TensorProduct.ringHom_ext` and evaluate both maps on pure
-- tensors.  Unfold `algHom`, use the computation rule for `Algebra.TensorProduct.lTensor`, and
-- finish with `one_smul` on the right factor.

-- Proof strategy: use `Algebra.TensorProduct.ringHom_ext`; the `lTensor` computation on a pure
-- tensor reduces the equality to `mul_smul g h b` in the right factor.

end Algebra.TensorProduct.RightAction

/-! The action is opt-in because actions transported from the two tensor factors
need not agree.  The lower priority preserves an already selected ambient action. -/

namespace Algebra.TensorProduct.RightAction

section

open scoped Algebra.TensorProduct.RightAction

variable {S : Type u} {A : Type v} {B : Type w} {G : Type x}
variable [CommSemiring S] [Semiring A] [Semiring B]
variable [Algebra S A] [Algebra S B]
variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G S B]

-- Proof strategy: unfold the scoped `action`, `hom`, and `algHom`; then apply the pure-tensor
-- computation rule for `Algebra.TensorProduct.lTensor`.

-- Proof strategy: rewrite `includeLeft a` as `a ⊗ₜ[S] 1`, apply `smul_tmul`, and simplify
-- with preservation of `1` by the semiring action.

-- Proof strategy: rewrite `includeRight b` as `1 ⊗ₜ[S] b` and apply `smul_tmul`.

-- Proof strategy: construct `SMulCommClass` and prove its field by tensor induction.  On pure
-- tensors use `smul_tmul`, the tensor scalar relation, and the ambient `SMulCommClass G S B`;
-- the zero and additive cases follow from the two semilinear actions.

end

end Algebra.TensorProduct.RightAction

