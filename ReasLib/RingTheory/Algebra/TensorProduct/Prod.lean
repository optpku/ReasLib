/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Tensor square of a product algebra

For two commutative algebras over a commutative ring `A`,
`Algebra.TensorProduct.prodTensorSquare` identifies the tensor square of their product
with the product of the four ordered pairwise tensor products over `A`.
The equivalence distributes the tensor product over the binary product in each argument.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorProduct

/-- The canonical decomposition of the tensor square of a product algebra into its
four pairwise tensor factors. -/
noncomputable def prodTensorSquare (A : Type u) (B₁ : Type v) (B₂ : Type w)
    [CommRing A] [CommRing B₁] [CommRing B₂] [Algebra A B₁] [Algebra A B₂] :
    (B₁ × B₂) ⊗[A] (B₁ × B₂) ≃ₐ[A]
      ((B₁ ⊗[A] B₁) × (B₁ ⊗[A] B₂)) × ((B₂ ⊗[A] B₁) × (B₂ ⊗[A] B₂)) :=
  (prodRight A A (B₁ × B₂) B₁ B₂).trans
    (AlgEquiv.prodCongr
      ((Algebra.TensorProduct.comm A (B₁ × B₂) B₁).trans (prodRight A A B₁ B₁ B₂))
      ((Algebra.TensorProduct.comm A (B₁ × B₂) B₂).trans (prodRight A A B₂ B₁ B₂)))

end Algebra.TensorProduct
