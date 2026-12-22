/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HessianSecant
public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Optimization.LineSearch.DescentDirection
public import ReasLib.Optimization.LineSearch.GradientAngle
public import ReasLib.Optimization.LineSearch.ProfileDeriv
public import ReasLib.Optimization.LineSearch.Wolfe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Wolfe–Powell steps for strongly convex objectives

For a twice continuously differentiable, strongly convex objective on a real
Hilbert space with a global upper Hessian bound, this module gives two-sided
bounds on the displacement of a weak Wolfe–Powell step. The bounds are
proportional to the gradient norm times the cosine of the angle between the
search direction and the negative gradient.

The lower bound and sufficient decrease give an objective decrease
proportional to the squared gradient norm times the squared cosine.
Strong convexity then gives a one-step contraction of the objective gap
to a global minimizer.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open scoped Gradient
open InnerProductGeometry

namespace LineSearch.Wolfe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f : E → ℝ) (m M : ℝ) (xk xkp1 dk : E) (αk ρ σ : ℝ)

omit [CompleteSpace E] in
private theorem step_displacement_eq_smul_direction
    (hStep : xkp1 = xk + αk • dk) :
    xkp1 - xk = αk • dk := by
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    congrArg (fun z : E ↦ z - xk) hStep

/-- The negative gradient pairing with a positive step, divided by its norm, is
`‖∇ f xk‖ * cos θk`, where `θk` is the angle from the direction to the negative gradient. -/
private theorem neg_gradientInner_div_stepNorm_eq_gradientNorm_mul_cos
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe : WolfePowellCondition (LineSearch.profile f xk dk)
      (deriv (LineSearch.profile f xk dk)) ρ σ αk) :
    -(inner ℝ (∇ f xk) (xkp1 - xk)) / ‖xkp1 - xk‖ =
      ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) := by
  -- Transport the cosine identity across the positive Wolfe step `xkp1 - xk = αk • dk`.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨_, hαk_pos, _, _⟩
  calc
    -(inner ℝ (∇ f xk) (xkp1 - xk)) / ‖xkp1 - xk‖
        = -(inner ℝ (∇ f xk) (αk • dk)) / ‖αk • dk‖ := by
            rw [step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk)
              (αk := αk) hStep]
    _ = -(inner ℝ (∇ f xk) (αk • dk)) / (αk * ‖dk‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαk_pos.le]
    _ = -(αk * inner ℝ (∇ f xk) dk) / (αk * ‖dk‖) := by
          rw [inner_smul_right]
    _ = -(inner ℝ (∇ f xk) dk) / ‖dk‖ := by
          field_simp [hαk_pos.ne']
    _ = -(inner ℝ (∇ f xk) dk / ‖dk‖) := by
          ring
    _ = ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) := by
          simpa using
            (LineSearch.norm_gradient_mul_cos_angle
              f xk dk).symm

/-- The negative gradient pairing with a nonzero positive step is
`‖∇ f xk‖ * ‖xkp1 - xk‖ * cos θk` for the angle `θk` to the negative gradient. -/
private theorem neg_gradientInner_step_eq_gradientNorm_mul_stepNorm_mul_cos
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe : WolfePowellCondition (LineSearch.profile f xk dk)
      (deriv (LineSearch.profile f xk dk)) ρ σ αk) :
    -(inner ℝ (∇ f xk) (xkp1 - xk)) =
      ‖∇ f xk‖ * ‖xkp1 - xk‖ * Real.cos (angle dk (-∇ f xk)) := by
  -- Clear the positive step norm denominator from the normalized cosine identity.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨_, hαk_pos, _, _⟩
  have hstep_ne : xkp1 - xk ≠ 0 := by
    rw [step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep]
    exact smul_ne_zero hαk_pos.ne' hDescent.direction_ne
  have hratio :=
    neg_gradientInner_div_stepNorm_eq_gradientNorm_mul_cos
      (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ) (σ := σ)
      hStep hDescent hWolfe
  have hclear :
      -(inner ℝ (∇ f xk) (xkp1 - xk)) =
        (‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk))) * ‖xkp1 - xk‖ := by
    exact (div_eq_iff (norm_ne_zero_iff.mpr hstep_ne)).mp hratio
  simpa [mul_assoc, mul_left_comm, mul_comm] using hclear

/-- On a complete real inner product space, let `f : E → ℝ` be twice
continuously differentiable and uniformly, equivalently strongly, convex with modulus `m > 0`,
assume the global upper Hessian bound `(iteratedFDeriv ℝ 2 f y) ![u, u] ≤ M * ‖u‖ ^ (2 : ℕ)`
for every `y` and `u`, with `M > 0`. Let `xkp1 = xk + αk • dk` be a weak
Wolfe–Powell step along a strict descent direction for the ray profile
`LineSearch.profile f xk dk` with parameters `ρ, σ`. Writing
`cos θk = Real.cos (angle dk (-∇ f xk))`, the step displacement
`xkp1 - xk` satisfies
`((1 - σ) / M) * ‖∇ f xk‖ * cos θk ≤ ‖xkp1 - xk‖ ≤
  (2 * (1 - ρ) / m) * ‖∇ f xk‖ * cos θk`. -/
theorem stepNormBounds_of_strongConvex
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hM : 0 < M)
    (hStrong : StrongConvexOn Set.univ m f)
    (hUpperHessian :
      ∀ y u : E,
        (iteratedFDeriv ℝ 2 f y) ![u, u] ≤ M * ‖u‖ ^ (2 : ℕ))
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe : WolfePowellCondition (LineSearch.profile f xk dk)
      (deriv (LineSearch.profile f xk dk)) ρ σ αk) :
    ((1 - σ) / M) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) ≤
        ‖xkp1 - xk‖ ∧
      ‖xkp1 - xk‖ ≤
        (2 * (1 - ρ) / m) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) := by
  -- Weak curvature and the Hessian secant bound give the lower estimate.
  -- Strong convex support and sufficient decrease give the upper estimate.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨hParams, hαk_pos, hDec, hCurv⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ_pos, hρ_lt_sigma, hσ_lt_one⟩
  let s : E := xkp1 - xk
  have hDiff0_f : DifferentiableAt ℝ f xk := hDescent.differentiableAt
  have hDiffStep_f : DifferentiableAt ℝ f xkp1 :=
    ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xkp1).differentiableAt (by norm_num)
  have hstep_ne : s ≠ 0 := by
    rw [show s = xkp1 - xk by rfl,
      step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep]
    exact smul_ne_zero hαk_pos.ne' hDescent.direction_ne
  have hstep_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hstep_ne
  have hDeriv0 :
      deriv (LineSearch.profile f xk dk) 0 = inner ℝ (∇ f xk) dk := by
    have hDiff0_line : DifferentiableAt ℝ f (xk + (0 : ℝ) • dk) := by
      simpa [zero_smul] using hDiff0_f
    simpa [LineSearch.profile_zero] using
      deriv_lineSearchObjective_apply f xk dk 0 hDiff0_line
  have hDerivα :
      deriv (LineSearch.profile f xk dk) αk = inner ℝ (∇ f xkp1) dk := by
    have hDiffα_line : DifferentiableAt ℝ f (xk + αk • dk) := by
      simpa [hStep] using hDiffStep_f
    simpa [hStep] using
      deriv_lineSearchObjective_apply f xk dk αk hDiffα_line
  have hCurvScaled :
      σ * inner ℝ (∇ f xk) s ≤ inner ℝ (∇ f xkp1) s := by
    have hCurv' : σ * inner ℝ (∇ f xk) dk ≤ inner ℝ (∇ f xkp1) dk := by
      simpa [hDeriv0, hDerivα] using hCurv
    have hMul := mul_le_mul_of_nonneg_left hCurv' hαk_pos.le
    simpa [s,
      step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
      inner_smul_right, mul_assoc, mul_left_comm, mul_comm] using hMul
  have hCurvatureDiff :
      (1 - σ) * (-(inner ℝ (∇ f xk) s)) ≤ inner ℝ (∇ f xkp1 - ∇ f xk) s := by
    calc
      (1 - σ) * (-(inner ℝ (∇ f xk) s)) = (σ - 1) * inner ℝ (∇ f xk) s := by
        ring
      _ ≤ inner ℝ (∇ f xkp1) s - inner ℝ (∇ f xk) s := by
        linarith
      _ = inner ℝ (∇ f xkp1 - ∇ f xk) s := by
        rw [inner_sub_left]
  have hSecant :
      inner ℝ (∇ f xkp1 - ∇ f xk) s ≤ M * ‖s‖ ^ (2 : ℕ) :=
    inner_gradient_sub_le_of_hessian_upper_bound f M hC2 hUpperHessian xk xkp1
  have hLowerCore :
      (1 - σ) * (-(inner ℝ (∇ f xk) s)) ≤ M * ‖s‖ ^ (2 : ℕ) := by
    exact le_trans hCurvatureDiff hSecant
  have hLowerDiv :
      ((1 - σ) * (-(inner ℝ (∇ f xk) s))) / (M * ‖s‖) ≤ ‖s‖ := by
    refine (div_le_iff₀ (mul_pos hM hstep_norm_pos)).2 ?_
    nlinarith [hLowerCore]
  have hLowerRatio :
      ((1 - σ) / M) * (-(inner ℝ (∇ f xk) s) / ‖s‖) ≤ ‖s‖ := by
    calc
      ((1 - σ) / M) * (-(inner ℝ (∇ f xk) s) / ‖s‖) =
          ((1 - σ) * (-(inner ℝ (∇ f xk) s))) / (M * ‖s‖) := by
            field_simp [hM.ne', hstep_norm_pos.ne']
      _ ≤ ‖s‖ := hLowerDiv
  have hLower :
      ((1 - σ) / M) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) ≤ ‖s‖ := by
    calc
      ((1 - σ) / M) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) =
          ((1 - σ) / M) * (-(inner ℝ (∇ f xk) s) / ‖s‖) := by
            simpa [s, mul_assoc, mul_left_comm, mul_comm] using
              congrArg (fun t : ℝ ↦ ((1 - σ) / M) * t)
                (neg_gradientInner_div_stepNorm_eq_gradientNorm_mul_cos
                  (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ)
                  (σ := σ) hStep hDescent hWolfe).symm
      _ ≤ ‖s‖ := hLowerRatio
  have hDecStep :
      f xkp1 ≤ f xk + ρ * inner ℝ (∇ f xk) s := by
    have hDec' :
        f xkp1 ≤ f xk + ρ * αk * inner ℝ (∇ f xk) dk := by
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hStep, hDeriv0] using hDec
    simpa [s,
      step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
      inner_smul_right, mul_assoc, mul_left_comm, mul_comm] using hDec'
  have hSupport :
      f xkp1 ≥ f xk + inner ℝ (∇ f xk) s + (m / 2) * ‖s‖ ^ (2 : ℕ) := by
    have hDiff : DifferentiableAt ℝ f xk :=
      ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xk).differentiableAt (by norm_num)
    simpa only [s, inner_gradient_left] using
      hStrong.firstOrder_of_hasFDerivAt hDiff.hasFDerivAt
        (Set.mem_univ xk) (Set.mem_univ xkp1)
  have hUpperCore :
      (m / 2) * ‖s‖ ^ (2 : ℕ) ≤ (1 - ρ) * (-(inner ℝ (∇ f xk) s)) := by
    linarith
  have hUpperCos :
      (m / 2) * ‖s‖ ^ (2 : ℕ) ≤
        (1 - ρ) * (‖∇ f xk‖ * ‖s‖ * Real.cos (angle dk (-∇ f xk))) := by
    have hUpperCore' :
        (m / 2) * ‖xkp1 - xk‖ ^ (2 : ℕ) ≤
          (1 - ρ) * (-(inner ℝ (∇ f xk) (xkp1 - xk))) := by
      simpa [s] using hUpperCore
    have hUpperCos' :
        (m / 2) * ‖xkp1 - xk‖ ^ (2 : ℕ) ≤
          (1 - ρ) * (‖∇ f xk‖ * ‖xkp1 - xk‖ * Real.cos (angle dk (-∇ f xk))) := by
      rwa [neg_gradientInner_step_eq_gradientNorm_mul_stepNorm_mul_cos
        (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ) (σ := σ)
        hStep hDescent hWolfe] at hUpperCore'
    simpa [s] using hUpperCos'
  have hUpper :
      ‖s‖ ≤ (2 * (1 - ρ) / m) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) := by
    have hUpperDiv :
        ‖s‖ ≤
          ((1 - ρ) * (‖∇ f xk‖ * ‖s‖ * Real.cos (angle dk (-∇ f xk)))) / ((m / 2) * ‖s‖) := by
      refine (le_div_iff₀ ?_).2 ?_
      · positivity
      · simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hUpperCos
    calc
      ‖s‖ ≤ ((1 - ρ) * (‖∇ f xk‖ * ‖s‖ * Real.cos (angle dk (-∇ f xk)))) / ((m / 2) * ‖s‖) := hUpperDiv
      _ = (2 * (1 - ρ) / m) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) := by
            field_simp [hm.ne', hstep_norm_pos.ne']
  exact ⟨by simpa [s] using hLower, by simpa [s, mul_assoc, mul_left_comm, mul_comm] using hUpper⟩

/-- For a globally C², strongly convex objective with a positive global quadratic Hessian
upper bound `M`, a weak Wolfe–Powell step along a strict descent direction decreases the
objective by at least `ρ * ((1 - σ) / M) * ‖∇ f xk‖² * cos² θk`, where `θk` is the angle
between the search direction and the negative gradient. -/
theorem objectiveDecrease_of_strongConvex
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hM : 0 < M)
    (hStrong : StrongConvexOn Set.univ m f)
    (hUpperHessian :
      ∀ y u : E,
        (iteratedFDeriv ℝ 2 f y) ![u, u] ≤ M * ‖u‖ ^ (2 : ℕ))
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe : WolfePowellCondition (LineSearch.profile f xk dk)
      (deriv (LineSearch.profile f xk dk)) ρ σ αk) :
    f xkp1 - f xk ≤
      -ρ * ((1 - σ) / M) * ‖∇ f xk‖ ^ (2 : ℕ) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) := by
  -- Combine Armijo sufficient decrease with the lower bound on the displacement norm.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨hParams, _, hDec, _⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ_pos, _, hσ_lt_one⟩
  let s : E := xkp1 - xk
  have hBounds :=
    stepNormBounds_of_strongConvex
      (f := f) (m := m) (M := M) (xk := xk) (xkp1 := xkp1) (dk := dk)
      (αk := αk) (ρ := ρ) (σ := σ) hC2 hm hM hStrong hUpperHessian hStep hDescent hWolfe
  have hLower :
      ((1 - σ) / M) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) ≤ ‖s‖ := by
    simpa [s] using hBounds.1
  have hDiff0_f : DifferentiableAt ℝ f xk := hDescent.differentiableAt
  have hDeriv0 :
      deriv (LineSearch.profile f xk dk) 0 = inner ℝ (∇ f xk) dk := by
    have hDiff0_line : DifferentiableAt ℝ f (xk + (0 : ℝ) • dk) := by
      simpa [zero_smul] using hDiff0_f
    simpa [LineSearch.profile_zero] using
      deriv_lineSearchObjective_apply f xk dk 0 hDiff0_line
  have hDecStep :
      f xkp1 - f xk ≤ ρ * inner ℝ (∇ f xk) s := by
    have hDec' :
        f xkp1 ≤ f xk + ρ * αk * inner ℝ (∇ f xk) dk := by
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hStep, hDeriv0] using hDec
    have hStepInner :
        ρ * αk * inner ℝ (∇ f xk) dk = ρ * inner ℝ (∇ f xk) s := by
      rw [show s = xkp1 - xk by rfl,
        step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
        inner_smul_right]
      ring
    linarith
  have hDecCos :
      f xkp1 - f xk ≤ -ρ * (‖∇ f xk‖ * ‖s‖ * Real.cos (angle dk (-∇ f xk))) := by
    have hPair :
        inner ℝ (∇ f xk) (xkp1 - xk) =
          -(‖∇ f xk‖ * ‖xkp1 - xk‖ * Real.cos (angle dk (-∇ f xk))) := by
      linarith
        [neg_gradientInner_step_eq_gradientNorm_mul_stepNorm_mul_cos
          (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ) (σ := σ)
          hStep hDescent hWolfe]
    have hDecStep' :
        f xkp1 - f xk ≤ ρ * inner ℝ (∇ f xk) (xkp1 - xk) := by
      simpa [s] using hDecStep
    have hDecStep'' :
        f xkp1 - f xk ≤ -(ρ * (‖∇ f xk‖ * ‖xkp1 - xk‖ * Real.cos (angle dk (-∇ f xk)))) := by
      rwa [hPair, mul_neg] at hDecStep'
    simpa [s, mul_assoc, mul_left_comm, mul_comm] using hDecStep''
  have hCosNonneg : 0 ≤ ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)) := by
    have hRatio :=
      neg_gradientInner_div_stepNorm_eq_gradientNorm_mul_cos
        (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ) (σ := σ)
        hStep hDescent hWolfe
    have hstep_ne : s ≠ 0 := by
      rw [show s = xkp1 - xk by rfl,
        step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep]
      rcases wolfePowellCondition_iff.mp hWolfe with ⟨_, hαk_pos, _, _⟩
      exact smul_ne_zero hαk_pos.ne' hDescent.direction_ne
    have hInnerNeg :
        inner ℝ (∇ f xk) s < 0 := by
      rw [show s = xkp1 - xk by rfl,
        step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
        inner_smul_right]
      rcases wolfePowellCondition_iff.mp hWolfe with ⟨_, hαk_pos, _, _⟩
      nlinarith [hDescent.inner_gradient_neg, hαk_pos]
    have hPos :
        0 < -(inner ℝ (∇ f xk) s) / ‖s‖ := by
      exact div_pos (by linarith) (norm_pos_iff.mpr hstep_ne)
    rw [← hRatio]
    linarith
  have hProduct :
      -ρ * (‖∇ f xk‖ * ‖s‖ * Real.cos (angle dk (-∇ f xk))) ≤
        -ρ * (((1 - σ) / M) * ‖∇ f xk‖ ^ (2 : ℕ) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ)) := by
    have hCoeff_nonpos : -ρ * (‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk))) ≤ 0 := by
      nlinarith [hCosNonneg, hρ_pos]
    have hMul :
        (-ρ * (‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)))) * ‖s‖ ≤
          (-ρ * (‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk)))) *
            (((1 - σ) / M) * ‖∇ f xk‖ * Real.cos (angle dk (-∇ f xk))) := by
      exact mul_le_mul_of_nonpos_left hLower hCoeff_nonpos
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hMul
  calc
    f xkp1 - f xk ≤ -ρ * (‖∇ f xk‖ * ‖s‖ * Real.cos (angle dk (-∇ f xk))) := hDecCos
    _ ≤ -ρ * (((1 - σ) / M) * ‖∇ f xk‖ ^ (2 : ℕ) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ)) := hProduct
    _ = -ρ * ((1 - σ) / M) * ‖∇ f xk‖ ^ (2 : ℕ) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) := by
          ring

/-- For a globally C² objective strongly convex with modulus `m > 0` and with a positive
global quadratic Hessian upper bound `M`, a weak Wolfe–Powell step along a strict descent
direction contracts the objective gap to a global minimizer `xStar`
according to
`f xkp1 - f xStar ≤
  (1 - ρ * m * ((1 - σ) / M) * cos θk ^ 2) * (f xk - f xStar)`,
where `cos θk = Real.cos (angle dk (-∇ f xk))`. -/
theorem suboptimalityContraction_of_strongConvex
    (xStar : E)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hM : 0 < M)
    (hStrong : StrongConvexOn Set.univ m f)
    (hUpperHessian :
      ∀ y u : E,
        (iteratedFDeriv ℝ 2 f y) ![u, u] ≤ M * ‖u‖ ^ (2 : ℕ))
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe : WolfePowellCondition (LineSearch.profile f xk dk)
      (deriv (LineSearch.profile f xk dk)) ρ σ αk)
    (hMin : IsMinOn f Set.univ xStar) :
    f xkp1 - f xStar ≤
      (1 - ρ * m * ((1 - σ) / M) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ)) *
        (f xk - f xStar) := by
  -- Combine the Wolfe decrease estimate with the gradient bound on the objective gap.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨hParams, _, _, _⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ_pos, _, hσ_lt_one⟩
  have hDiffk : DifferentiableAt ℝ f xk :=
    ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xk).differentiableAt (by norm_num)
  have hDecrease :=
    objectiveDecrease_of_strongConvex
      (f := f) (m := m) (M := M) (xk := xk) (xkp1 := xkp1) (dk := dk)
      (αk := αk) (ρ := ρ) (σ := σ) hC2 hm hM hStrong hUpperHessian hStep hDescent hWolfe
  have hGap :=
    StrongConvexOn.sub_globalMin_le_inv_mul_norm_gradient_sq
      f m xk xStar hm hStrong hDiffk hMin
  have hGapMul :
      m * (f xk - f xStar) ≤ ‖∇ f xk‖ ^ (2 : ℕ) := by
    have hMul := mul_le_mul_of_nonneg_left hGap hm.le
    simpa [div_eq_mul_inv, hm.ne', mul_assoc, mul_left_comm, mul_comm] using hMul
  have hDecreaseGap :
      f xkp1 - f xk ≤
        -ρ * ((1 - σ) / M) * (m * (f xk - f xStar)) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) := by
    have hCoeff_nonpos :
        -ρ * ((1 - σ) / M) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) ≤ 0 := by
      have hσ_pos : 0 < 1 - σ := by linarith
      have hCoeff_nonneg : 0 ≤ ρ * ((1 - σ) / M) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) := by
        positivity
      nlinarith
    have hScaled :
        (-ρ * ((1 - σ) / M) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ)) * ‖∇ f xk‖ ^ (2 : ℕ) ≤
          (-ρ * ((1 - σ) / M) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ)) * (m * (f xk - f xStar)) := by
      exact mul_le_mul_of_nonpos_left hGapMul hCoeff_nonpos
    have hScaled' :
        -ρ * ((1 - σ) / M) * ‖∇ f xk‖ ^ (2 : ℕ) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) ≤
          -ρ * ((1 - σ) / M) * (m * (f xk - f xStar)) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hScaled
    exact le_trans hDecrease hScaled'
  have hFinal :
      f xkp1 - f xk ≤
        -(ρ * m * ((1 - σ) / M) * (Real.cos (angle dk (-∇ f xk))) ^ (2 : ℕ)) * (f xk - f xStar) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hDecreaseGap
  linarith

end LineSearch.Wolfe
