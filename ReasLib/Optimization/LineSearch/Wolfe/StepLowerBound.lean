/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch

public section

/-!
# Quantitative lower bounds for Wolfe steps

This file isolates the algebraic part of the standard Lipschitz-gradient line-search
estimate.  The hypotheses are phrased in terms of the endpoint gradient pairing and a
secant norm bound, so objective-specific adapters can reuse the result independently.
-/

noncomputable section

universe u

namespace LineSearch.Wolfe

/-- For a positive step, weak-Wolfe curvature and a Lipschitz secant estimate imply the
unnormalised step bound
`(1 - c₂) * (-⟪g,d⟫) ≤ L * α * ‖d‖ ^ 2`. -/
theorem curvature_gap_le_step_mul_norm_sq
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₂ α L : ℝ} {d g gNext : E}
    (hc₂ : c₂ < 1) (hα : 0 < α)
    (hcurv : c₂ * inner ℝ g (α • d) ≤ inner ℝ gNext (α • d))
    (hsec : ‖gNext - g‖ ≤ L * ‖α • d‖) :
    (1 - c₂) * (-inner ℝ g d) ≤ L * α * ‖d‖ ^ 2 := by
  have hcurvScaled : c₂ * inner ℝ g d ≤ inner ℝ gNext d := by
    have hscaled : α * (c₂ * inner ℝ g d) ≤ α * inner ℝ gNext d := by
      simpa only [real_inner_smul_right, mul_assoc, mul_left_comm, mul_comm] using hcurv
    exact le_of_mul_le_mul_left hscaled hα
  have hcoeff : 0 < 1 - c₂ := sub_pos.mpr hc₂
  have hpair : (1 - c₂) * (-inner ℝ g d) ≤ inner ℝ (gNext - g) d := by
    rw [inner_sub_left]
    nlinarith only [hcurvScaled]
  have hpairNorm : inner ℝ (gNext - g) d ≤ ‖gNext - g‖ * ‖d‖ :=
    real_inner_le_norm _ _
  have hnormStep : ‖α • d‖ = α * ‖d‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have hsecNorm : ‖gNext - g‖ ≤ L * (α * ‖d‖) := by
    simpa only [hnormStep] using hsec
  have hnormD : 0 ≤ ‖d‖ := norm_nonneg d
  have hupper : ‖gNext - g‖ * ‖d‖ ≤ L * α * ‖d‖ ^ 2 := by
    calc
      ‖gNext - g‖ * ‖d‖ ≤ (L * (α * ‖d‖)) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hsecNorm hnormD
      _ = L * α * ‖d‖ ^ 2 := by ring
  exact hpair.trans (hpairNorm.trans hupper)

/-- Weak-Wolfe curvature and an endpoint Lipschitz secant estimate bound the length
parameter of a positive step along a nonzero direction when `L > 0`. -/
theorem step_lower_bound_of_weak_curvature
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₂ α L : ℝ} {d g gNext : E}
    (hc₂ : c₂ < 1) (hα : 0 < α) (hL : 0 < L) (hd : d ≠ 0)
    (hcurv : c₂ * inner ℝ g (α • d) ≤ inner ℝ gNext (α • d))
    (hsec : ‖gNext - g‖ ≤ L * ‖α • d‖) :
    ((1 - c₂) * (-inner ℝ g d)) / (L * ‖d‖ ^ 2) ≤ α := by
  have hmain := curvature_gap_le_step_mul_norm_sq hc₂ hα hcurv hsec
  have hnormD : 0 < ‖d‖ := (norm_pos_iff.mpr hd)
  have hden : 0 < L * ‖d‖ ^ 2 := by
    exact mul_pos hL (sq_pos_of_pos hnormD)
  apply (div_le_iff₀ hden).2
  nlinarith [hmain]

end LineSearch.Wolfe

namespace LineSearch.IsWeakWolfe

/-- A weak-Wolfe certificate with a global `L`-Lipschitz gradient, for `L > 0`, bounds
the step parameter `α > 0` along `d ≠ 0` from below by the curvature gap divided by
`L * ‖d‖ ^ 2`. -/
theorem step_lower_bound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c₁ c₂ α L : ℝ} {f : E → ℝ} {x d : E}
    (h : LineSearch.IsWeakWolfe c₁ c₂ f x (α • d))
    (hα : 0 < α) (hL : 0 < L) (hd : d ≠ 0)
    (hLip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    ((1 - c₂) * (-inner ℝ (gradient f x) d)) / (L * ‖d‖ ^ 2) ≤ α := by
  have hsec : ‖gradient f (x + α • d) - gradient f x‖ ≤ L * ‖α • d‖ := by
    simpa only [add_sub_cancel_left] using hLip (x + α • d) x
  exact Wolfe.step_lower_bound_of_weak_curvature h.c₂_lt_one hα hL hd h.weakCurvature hsec

/-- For a positive weak-Wolfe step in the steepest-descent direction (the nonzero negative
gradient), a global `L`-Lipschitz gradient with `L > 0` gives the lower bound `(1 - c₂) / L`. -/
theorem step_lower_bound_negGradient
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c₁ c₂ α L : ℝ} {f : E → ℝ} {x : E}
    (h : LineSearch.IsWeakWolfe c₁ c₂ f x (α • (-gradient f x)))
    (hα : 0 < α) (hL : 0 < L) (hgrad : gradient f x ≠ 0)
    (hLip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    (1 - c₂) / L ≤ α := by
  have hgeneral := step_lower_bound h hα hL (neg_ne_zero.mpr hgrad) hLip
  have hnorm : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hsq : 0 < ‖gradient f x‖ ^ 2 := sq_pos_of_pos hnorm
  have hcancel :
      ((1 - c₂) * (-inner ℝ (gradient f x) (-gradient f x))) /
          (L * ‖-gradient f x‖ ^ 2) = (1 - c₂) / L := by
    simp only [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_neg]
    rw [mul_comm L, div_mul_eq_div_div, mul_div_cancel_right₀ _ (ne_of_gt hsq)]
  rw [hcancel] at hgeneral
  exact hgeneral

/-- A positive weak-Wolfe step along a descent direction `d` gives the one-step Zoutendijk
bound on the objective decrease. If the gradient is globally `L`-Lipschitz with `L > 0`, the
decrease is at least `c₁ * (1 - c₂) * (inner ℝ (gradient f x) d) ^ 2 / (L * ‖d‖ ^ 2)`. -/
theorem decrease_lower_bound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c₁ c₂ α L : ℝ} {f : E → ℝ} {x d : E}
    (h : LineSearch.IsWeakWolfe c₁ c₂ f x (α • d))
    (hα : 0 < α) (hL : 0 < L) (hd : d ≠ 0)
    (hdescent : inner ℝ (gradient f x) d < 0)
    (hLip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    c₁ * (1 - c₂) * (inner ℝ (gradient f x) d) ^ 2 /
        (L * ‖d‖ ^ 2) ≤ f x - f (x + α • d) := by
  have hαlower := step_lower_bound h hα hL hd hLip
  have hq : 0 < -inner ℝ (gradient f x) d := by
    linarith
  have hscale :
      c₁ * (-inner ℝ (gradient f x) d) *
          (((1 - c₂) * (-inner ℝ (gradient f x) d)) / (L * ‖d‖ ^ 2)) ≤
        c₁ * (-inner ℝ (gradient f x) d) * α := by
    exact mul_le_mul_of_nonneg_left hαlower (mul_nonneg h.c₁_pos.le hq.le)
  have hratio :
      c₁ * (-inner ℝ (gradient f x) d) *
          (((1 - c₂) * (-inner ℝ (gradient f x) d)) / (L * ‖d‖ ^ 2)) =
        c₁ * (1 - c₂) * (inner ℝ (gradient f x) d) ^ 2 /
          (L * ‖d‖ ^ 2) := by
    rw [← mul_div_assoc]
    ring
  have hbound :
      c₁ * (1 - c₂) * (inner ℝ (gradient f x) d) ^ 2 /
          (L * ‖d‖ ^ 2) ≤
        c₁ * (-inner ℝ (gradient f x) d) * α := by
    rw [← hratio]
    exact hscale
  have hdecrease :
      c₁ * (-inner ℝ (gradient f x) d) * α ≤ f x - f (x + α • d) := by
    have harm := h.armijo
    rw [real_inner_smul_right] at harm
    nlinarith [harm]
  exact hbound.trans hdecrease

end LineSearch.IsWeakWolfe
