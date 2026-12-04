/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.LineSearch.QuadraticInterpolant
public import ReasLib.Optimization.LineSearch.Wolfe

/-!
# Quadratic interpolation for backtracking

The backtracking candidate is the stationary point of the quadratic model
that matches the line profile at zero and at the current trial, and matches
its derivative at zero. For a negative initial slope and an Armijo parameter
between zero and one half, rejection of a positive trial places the model
minimum strictly between zero and that trial.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

noncomputable section

namespace LineSearch

/-- The quadratic interpolation candidate for a real line profile `φ` at a trial step `τ₀`,
using the slope of `φ` at zero. -/
@[expose] def quadraticBacktrackingStep (φ : ℝ → ℝ) (τ₀ : ℝ) : ℝ :=
  -(deriv φ 0) * τ₀ ^ 2 / (2 * (φ τ₀ - φ 0 - deriv φ 0 * τ₀))

/-- The explicit quotient for the quadratic backtracking candidate in terms of the profile
values at zero and the trial step and the slope at zero. -/
theorem quadraticBacktrackingStep_def (φ : ℝ → ℝ) (τ₀ : ℝ) :
    quadraticBacktrackingStep φ τ₀ =
      -(deriv φ 0) * τ₀ ^ 2 / (2 * (φ τ₀ - φ 0 - deriv φ 0 * τ₀)) := rfl

/-- If the real line profile `φ` has derivative `d₀` at zero, the quadratic backtracking
candidate at the trial step `τ₀` is the interpolation quotient with slope `d₀`. -/
theorem quadraticBacktrackingStep_eq_of_hasDerivAt {φ : ℝ → ℝ} {τ₀ d₀ : ℝ}
    (h0 : HasDerivAt φ d₀ 0) :
    quadraticBacktrackingStep φ τ₀ =
      -d₀ * τ₀ ^ 2 / (2 * (φ τ₀ - φ 0 - d₀ * τ₀)) := by
  rw [quadraticBacktrackingStep_def]
  simp [h0.deriv]

/-- If Armijo sufficient decrease fails at a positive trial step `τ₀` with
initial derivative `d₀ < 0` and `0 < c₁ < 1 / 2`, the interpolation residual
exceeds half the predicted decrease `-d₀ * τ₀`. -/
private lemma halfSlopeGap_of_not_armijo {φ : ℝ → ℝ} {τ₀ d₀ c₁ : ℝ}
    (h0 : HasDerivAt φ d₀ 0) (hτ₀ : 0 < τ₀) (hd₀ : d₀ < 0) (hc₁₀ : 0 < c₁)
    (hc₁ : c₁ < (1 / 2 : ℝ)) (hfail : ¬ Wolfe.IsArmijoProfile φ τ₀ c₁) :
    (-d₀ * τ₀) / 2 < φ τ₀ - φ 0 - d₀ * τ₀ := by
  have hc₁_lt_one : c₁ < 1 := by
    linarith
  have hbds : Wolfe.ArmijoStepBounds τ₀ c₁ := by
    unfold Wolfe.ArmijoStepBounds
    exact ⟨hτ₀, hc₁₀, hc₁_lt_one⟩
  have hnot_le : ¬ φ τ₀ ≤ φ 0 + c₁ * τ₀ * deriv φ 0 := by
    intro hle
    apply hfail
    rw [Wolfe.IsArmijoProfile.iff]
    exact ⟨hbds, hle⟩
  have harmijo : φ 0 + c₁ * τ₀ * deriv φ 0 < φ τ₀ := by
    -- Negating the Armijo inequality turns failure into a strict inequality.
    linarith
  have hphi : φ 0 + c₁ * τ₀ * d₀ < φ τ₀ := by
    -- Replace `deriv φ 0` with the supplied slope `d₀`.
    simpa [h0.deriv] using harmijo
  have hmul_neg : τ₀ * d₀ < 0 := mul_neg_of_pos_of_neg hτ₀ hd₀
  have hhalf : c₁ * τ₀ * d₀ > (1 / 2 : ℝ) * τ₀ * d₀ := by
    -- Multiplying `c₁ < 1/2` by the negative quantity `τ₀ * d₀` reverses the order.
    simpa only [mul_assoc] using mul_lt_mul_of_neg_right hc₁ hmul_neg
  linarith

/-- If the profile has derivative `d₀` at zero and the trial step and residual are
nonzero, any stationary point of the interpolant equals the quadratic backtracking step. -/
theorem quadraticInterpolant_stationaryPoint_eq_quadraticBacktrackingStep
    {φ : ℝ → ℝ} {τ₀ d₀ τ₁ : ℝ} (h0 : HasDerivAt φ d₀ 0) (hτ₀ : τ₀ ≠ 0)
    (hden : φ τ₀ - φ 0 - d₀ * τ₀ ≠ 0)
    (hstat : deriv (quadraticInterpolant φ τ₀ d₀) τ₁ = 0) :
    τ₁ = quadraticBacktrackingStep φ τ₀ := by
  rw [quadraticBacktrackingStep_eq_of_hasDerivAt h0]
  exact quadraticInterpolant_stationaryPoint_formula hτ₀ hden hstat

/-- If Armijo sufficient decrease fails at a positive trial step `τ₀` with initial
derivative `d₀ < 0` and `0 < c₁ < 1 / 2`, the quadratic backtracking step
globally minimizes the quadratic interpolant and lies in `Set.Ioo 0 τ₀`. -/
theorem quadraticBacktrackingStep_isMinOn_and_mem_Ioo {φ : ℝ → ℝ} {τ₀ d₀ c₁ : ℝ}
    (h0 : HasDerivAt φ d₀ 0) (hτ₀ : 0 < τ₀) (hd₀ : d₀ < 0) (hc₁₀ : 0 < c₁)
    (hc₁ : c₁ < (1 / 2 : ℝ)) (hfail : ¬ Wolfe.IsArmijoProfile φ τ₀ c₁) :
    IsMinOn (quadraticInterpolant φ τ₀ d₀) Set.univ (quadraticBacktrackingStep φ τ₀) ∧
      quadraticBacktrackingStep φ τ₀ ∈ Set.Ioo 0 τ₀ := by
  have hgap :=
    halfSlopeGap_of_not_armijo h0 hτ₀ hd₀ hc₁₀ hc₁ hfail
  have hhalfPos : 0 < (-d₀ * τ₀) / 2 :=
    div_pos (mul_pos (neg_pos.mpr hd₀) hτ₀) (by norm_num)
  have hdenPos : 0 < φ τ₀ - φ 0 - d₀ * τ₀ := by
    -- The gap estimate already forces the interpolation denominator to be positive.
    linarith
  have hτ₀ne : τ₀ ≠ 0 := ne_of_gt hτ₀
  have hden : φ τ₀ - φ 0 - d₀ * τ₀ ≠ 0 := ne_of_gt hdenPos
  have hstepDeriv :
      deriv (quadraticInterpolant φ τ₀ d₀) (quadraticBacktrackingStep φ τ₀) = 0 := by
    -- Substitute the explicit quadratic-backtracking formula into the derivative.
    rw [quadraticInterpolant_deriv]
    rw [quadraticBacktrackingStep_eq_of_hasDerivAt (φ := φ) (τ₀ := τ₀) h0]
    have htwoDen : 2 * (φ τ₀ - φ 0 - d₀ * τ₀) ≠ 0 := by
      nlinarith
    field_simp [hτ₀ne, hden, htwoDen]
    ring
  have hcoeffPos : 0 < (φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2 := by
    exact div_pos hdenPos (pow_pos hτ₀ 2)
  have hstepPos : 0 < quadraticBacktrackingStep φ τ₀ := by
    -- Both the numerator and denominator of the step quotient are positive.
    rw [quadraticBacktrackingStep_eq_of_hasDerivAt (φ := φ) (τ₀ := τ₀) h0]
    have hnumPos : 0 < -d₀ * τ₀ ^ 2 :=
      mul_pos (neg_pos.mpr hd₀) (pow_pos hτ₀ 2)
    have hden2Pos : 0 < 2 * (φ τ₀ - φ 0 - d₀ * τ₀) := by
      nlinarith
    exact div_pos hnumPos hden2Pos
  have hstepLt : quadraticBacktrackingStep φ τ₀ < τ₀ := by
    -- Compare the explicit step to `τ₀` using the same half-slope gap.
    rw [quadraticBacktrackingStep_eq_of_hasDerivAt (φ := φ) (τ₀ := τ₀) h0]
    have hden2Pos : 0 < 2 * (φ τ₀ - φ 0 - d₀ * τ₀) := by
      nlinarith
    rw [_root_.div_lt_iff₀ hden2Pos]
    have hscaled := mul_lt_mul_of_pos_right hgap hτ₀
    nlinarith only [hscaled]
  constructor
  · rw [isMinOn_univ_iff]
    intro τ
    have hsq := quadraticInterpolant_sub_stationary_eq hstepDeriv τ
    have hnonneg :
        0 ≤
          ((φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2) *
            (τ - quadraticBacktrackingStep φ τ₀) ^ 2 := by
      -- The square term is nonnegative and its coefficient is positive.
      exact mul_nonneg (le_of_lt hcoeffPos) (sq_nonneg _)
    linarith
  · exact ⟨hstepPos, hstepLt⟩

/-- If Armijo sufficient decrease fails at a positive trial step `τ₀` with initial
derivative `d₀ < 0` and `0 < c₁ < 1 / 2`, the quadratic backtracking step
globally minimizes the quadratic interpolant. -/
theorem quadraticBacktrackingStep_isMinOn {φ : ℝ → ℝ}
    {τ₀ d₀ c₁ : ℝ} (h0 : HasDerivAt φ d₀ 0) (hτ₀ : 0 < τ₀) (hd₀ : d₀ < 0)
    (hc₁₀ : 0 < c₁) (hc₁ : c₁ < (1 / 2 : ℝ))
    (hfail : ¬ Wolfe.IsArmijoProfile φ τ₀ c₁) :
    IsMinOn (quadraticInterpolant φ τ₀ d₀) Set.univ (quadraticBacktrackingStep φ τ₀) :=
  (quadraticBacktrackingStep_isMinOn_and_mem_Ioo h0 hτ₀ hd₀ hc₁₀ hc₁ hfail).1

/-- If Armijo sufficient decrease fails at a positive trial step `τ₀` with initial
derivative `d₀ < 0` and `0 < c₁ < 1 / 2`, the quadratic backtracking step
lies in `Set.Ioo 0 τ₀`. -/
theorem quadraticBacktrackingStep_mem_Ioo_of_not_armijo
    {φ : ℝ → ℝ} {τ₀ d₀ c₁ : ℝ} (h0 : HasDerivAt φ d₀ 0) (hτ₀ : 0 < τ₀)
    (hd₀ : d₀ < 0) (hc₁₀ : 0 < c₁) (hc₁ : c₁ < (1 / 2 : ℝ))
    (hfail : ¬ Wolfe.IsArmijoProfile φ τ₀ c₁) :
    quadraticBacktrackingStep φ τ₀ ∈ Set.Ioo 0 τ₀ :=
  (quadraticBacktrackingStep_isMinOn_and_mem_Ioo h0 hτ₀ hd₀ hc₁₀ hc₁ hfail).2

end LineSearch
