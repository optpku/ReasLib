/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Operator norms of the Hessian and second derivative

On a real Hilbert space, the operator norm of the derivative of the gradient
equals the operator norm of the derivative of the Fréchet derivative. The
inverse Riesz isometry takes the latter operator to the former. The same norm
also equals the norm of the order-two iterated Fréchet derivative as a
continuous multilinear map.
-/

public section

universe u

/- ReasLib/Analysis/Calculus/Gradient/HessianNorm.lean:
DFP-ReasBook-4-32-1, source statement norm_fderiv_gradient_eq_norm_fderiv_fderiv. -/
/-- Passing from the derivative covector to its Riesz-representing gradient preserves the
operator norm of the second Fréchet derivative. -/
theorem norm_fderiv_gradient_eq_norm_fderiv_fderiv
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  unfold gradient
  have hRiesz :
      fderiv ℝ
          (fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)) x =
        ((InnerProductSpace.toDual ℝ E).symm : StrongDual ℝ E →L[ℝ] E) ∘L
          fderiv ℝ (fderiv ℝ f) x := by
    have hfun :
        (fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)) =
          (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := rfl
    rw [hfun]
    exact LinearIsometryEquiv.comp_fderiv (InnerProductSpace.toDual ℝ E).symm
  rw [hRiesz]
  exact LinearIsometry.norm_toContinuousLinearMap_comp
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry

/- ReasLib/Analysis/Calculus/Gradient/HessianNorm.lean:
DFP-ReasBook-4-32-1, source statement norm_fderiv_gradient_eq_norm_iteratedFDeriv_two. -/
/-- The Hessian operator norm also agrees with the norm of the order-two iterated
Fréchet derivative. -/
theorem norm_fderiv_gradient_eq_norm_iteratedFDeriv_two
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  calc
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ :=
      norm_fderiv_gradient_eq_norm_fderiv_fderiv f x
    _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ :=
      (norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f)).symm
    _ = ‖iteratedFDeriv ℝ 2 f x‖ :=
      norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (n := 1)
