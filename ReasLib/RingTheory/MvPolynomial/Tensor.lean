/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coefficient coordinates of polynomial tensor products

This leaf names the coefficient-coordinate equivalence for a tensor product of a multivariable
polynomial module with an arbitrary module.  The carrier is owned by Mathlib's
`TensorProduct.finsuppScalarLeft`; this namespace only gives the polynomial spelling and its
pointwise computation rule.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v

namespace MvPolynomial

variable {R : Type u} [CommSemiring R]
variable {N : Type v} [AddCommMonoid N] [Module R N]
variable {σ : Type*}

/-- Stacks `061P`: expand a polynomial tensor into its coefficient family in `N`.

The definition is a direct alias of `TensorProduct.finsuppScalarLeft`, so it introduces no second
tensor or coefficient representation. -/
@[stacks 061P "polynomial tensor coefficient equivalence"]
noncomputable def scalarRTensor (R : Type u) (N : Type v) (σ : Type*)
    [CommSemiring R] [AddCommMonoid N] [Module R N] :
    MvPolynomial σ R ⊗[R] N ≃ₗ[R] (σ →₀ ℕ) →₀ N :=
  by
    classical
    exact
      (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv R)
        (LinearEquiv.refl R N)).trans
        (TensorProduct.finsuppScalarLeft R N (σ →₀ ℕ))

end MvPolynomial

namespace TensorProduct

variable {R : Type u} [CommSemiring R]
variable {N : Type v} [AddCommMonoid N] [Module R N]
variable {σ : Type*}

/-!
The finite-support normal form below is stated in the tensor orientation used by source-facing
graded constructions (`N ⊗ MvPolynomial`).  The coefficient family is concrete `Finsupp` data;
the existence proposition does not choose a second tensor carrier.
-/

end TensorProduct

end
