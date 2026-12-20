/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section

open scoped TensorProduct

/-!
# Left tensor maps for exterior powers

@stack 052U

This file provides the canonical map which prepends a mapped factor to an exterior power.
-/

namespace exteriorPower

universe u v w

section

variable {R : Type u} [CommRing R]
variable {M₂ : Type v} [AddCommGroup M₂] [Module R M₂]
variable {M₁ : Type w} [AddCommGroup M₁] [Module R M₁]

/-- The canonical map `M₂ ⊗[R] ⋀[R]^n M₁ → ⋀[R]^(n + 1) M₁` induced by `f`. -/
noncomputable def leftTensorMap (n : ℕ) (f : M₂ →ₗ[R] M₁) :
    M₂ ⊗[R] ⋀[R]^n M₁ →ₗ[R] ⋀[R]^(n + 1) M₁ :=
  TensorProduct.lift {
    toFun := fun x ↦ alternatingMapLinearEquiv ((ιMulti R (n + 1)).curryLeft (f x))
    map_add' x y := by
      ext m
      simp
    map_smul' r x := by
      ext m
      simp
  }

/-- The `R`-linear map which wedges a fixed element on the left of a homogeneous exterior form.

This is the specialization of `leftTensorMap` to the identity map on the left factor. -/
noncomputable def leftWedge (x : M₁) (n : ℕ) :
    ⋀[R]^n M₁ →ₗ[R] ⋀[R]^(n + 1) M₁ :=
  leftTensorMap n (LinearMap.id : M₁ →ₗ[R] M₁) ∘ₗ
    TensorProduct.mk R M₁ (⋀[R]^n M₁) x

/-- The degree-two left wedge map with a fixed first factor and an unbundled second factor.

This uses the canonical identification `M ≃ₗ[R] ⋀[R]^1 M` before applying `leftWedge`. -/
noncomputable def leftWedgeOne (x : M₁) : M₁ →ₗ[R] ⋀[R]^2 M₁ :=
  (leftWedge x 1).comp (oneEquiv R M₁).symm.toLinearMap

end

end exteriorPower
