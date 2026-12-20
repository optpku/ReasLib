/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Calculus.Gradient.OrthogonalSum.Hessian
public import ReasLib.Analysis.Calculus.FDeriv.Estimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Hölder Hessians and changes of coordinates

These estimates retain Hölder regularity under the coordinate changes used in
the DFP counterexample, and give the gradient remainder used for sharpness.
-/

public section

open scoped InnerProduct

/-- For a twice continuously differentiable real-valued function on a real Hilbert space,
a Hölder Hessian bound on `K` pulls back along a continuous linear equivalence `L` to its
preimage, with constant `‖L.toContinuousLinearMap‖ ^ 2 * C * ‖L.toContinuousLinearMap‖ ^ β`
for nonnegative `C` and `β`. -/
theorem hessianHolderOn_comp_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E ≃L[ℝ] F)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    {K : Set F}
    (h : ∀ x ∈ K, ∀ y ∈ K, ‖hessian f x - hessian f y‖ ≤ C * ‖x - y‖ ^ β) :
    ∀ x, L x ∈ K → ∀ y, L y ∈ K → ‖hessian (f ∘ L) x - hessian (f ∘ L) y‖ ≤
      (‖L.toContinuousLinearMap‖ ^ 2 * C * ‖L.toContinuousLinearMap‖ ^ β) *
        ‖x - y‖ ^ β := by
  have hdiff : Differentiable ℝ (gradient f) :=
    (hf.gradient_succ (n := 1)).differentiable_one
  intro x hx y hy
  rw [L.comp_right_hessian f x (hdiff _), L.comp_right_hessian f y (hdiff _),
    ← ContinuousLinearMap.pullback_sub]
  have hdist : ‖L x - L y‖ ≤ ‖L.toContinuousLinearMap‖ * ‖x - y‖ := by
    rw [← map_sub]
    exact L.toContinuousLinearMap.le_opNorm _
  calc
    ‖L.toContinuousLinearMap.pullback (hessian f (L x) - hessian f (L y))‖ ≤
        ‖L.toContinuousLinearMap‖ ^ 2 * ‖hessian f (L x) - hessian f (L y)‖ :=
      L.toContinuousLinearMap.norm_pullback_le _
    _ ≤ ‖L.toContinuousLinearMap‖ ^ 2 * (C * ‖L x - L y‖ ^ β) :=
      mul_le_mul_of_nonneg_left (h _ hx _ hy) (sq_nonneg _)
    _ ≤ ‖L.toContinuousLinearMap‖ ^ 2 *
        (C * (‖L.toContinuousLinearMap‖ * ‖x - y‖) ^ β) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      ring

/-- For a twice continuously differentiable real-valued function on a real Hilbert space,
a global Hölder Hessian bound pulls back along a continuous linear equivalence `L`,
with constant `‖L.toContinuousLinearMap‖ ^ 2 * C * ‖L.toContinuousLinearMap‖ ^ β`
for nonnegative `C` and `β`. -/
theorem hessianHolder_comp_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E ≃L[ℝ] F)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (h : ∀ x y, ‖hessian f x - hessian f y‖ ≤ C * ‖x - y‖ ^ β) :
    ∀ x y, ‖hessian (f ∘ L) x - hessian (f ∘ L) y‖ ≤
      (‖L.toContinuousLinearMap‖ ^ 2 * C * ‖L.toContinuousLinearMap‖ ^ β) *
        ‖x - y‖ ^ β := by
  have hset : ∀ x ∈ Set.univ, ∀ y ∈ Set.univ,
      ‖hessian f x - hessian f y‖ ≤ C * ‖x - y‖ ^ β := fun x _ y _ ↦ h x y
  exact fun x y ↦ hessianHolderOn_comp_continuousLinearEquiv hf L hC hβ hset
    x (Set.mem_univ _) y (Set.mem_univ _)

/-- A positive global one-half Hölder Hessian bound is preserved under a continuous
linear equivalence, with a positive constant on the transformed function. -/
theorem existsHessianHolderPullback
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E ≃L[ℝ] F)
    (h : ∃ C > 0, ∀ x y, ‖hessian f x - hessian f y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ x y,
      ‖hessian (f ∘ L) x - hessian (f ∘ L) y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := h
  let D := ‖L.toContinuousLinearMap‖ ^ 2 * C * ‖L.toContinuousLinearMap‖ ^ (1 / 2 : ℝ)
  have hD : 0 ≤ D := by positivity
  have hDpos : 0 < D + 1 := by positivity
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨D + 1, hDpos, ?_⟩
  intro x y
  apply (hessianHolder_comp_continuousLinearEquiv hf L hC.le hhalf h x y).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (norm_nonneg _) _)
