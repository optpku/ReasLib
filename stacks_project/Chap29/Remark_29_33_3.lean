/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.ExternalTensor
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

/-
Remark 29.33.3

For morphisms `X ⟶ S` and `Y ⟶ S`, external tensor product defines a functor from the
product of the additive categories of quasicoherent modules and finite-order relative
differential operators to the corresponding category on `X ×_S Y`; this functor is bilinear
on morphisms.
-/

section Affine

variable {R M M' N N' : Type u}
variable [CommRing R]
variable [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
variable [Module R M] [Module R M'] [Module R N] [Module R N']

#check
  (TensorProduct.map :
    (M →ₗ[R] M') → (N →ₗ[R] N') →
      TensorProduct R M N →ₗ[R] TensorProduct R M' N')

#check
  (TensorProduct.map_tmul :
    ∀ (D : M →ₗ[R] M') (E : N →ₗ[R] N') (m : M) (n : N),
      TensorProduct.map D E (m ⊗ₜ[R] n) = D m ⊗ₜ[R] E n)

end Affine
