/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.SuperlinearErrorBound
public import ReasLib.Analysis.Optimization.CubicRegularization
public import ReasLib.Optimization.Algorithms.RegularizedNewton.Trajectory
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decrement bounds for cubic regularization

The decrement along a relaxed regularized Newton trajectory is the Hessian
Lipschitz constant times the gradient norm divided by the square of the least
Hessian eigenvalue. Starting with a positive least eigenvalue and decrement at
most one quarter, the step and model-error estimates preserve both bounds.
The decrement satisfies a quadratic recurrence and a geometric bound with
ratio two thirds, which gives summability.

With the upper Hessian comparison as well, finite products of `1 ± δ_k` bound
the least eigenvalue. This yields uniform lower and upper factors of
`exp (-1)` and `exp (3 / 4)` relative to its initial value.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 4.
-/

public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RelaxedRegularizedNewtonIteration

variable {stepMap : ℝ → E → E} {L : ℝ}

/-- Initial spectral positivity, the initial quarter bound on the decrement, and the step,
lower Hessian, and successor gradient estimates along a relaxed regularized Newton trajectory. -/
structure HasCubicRegularizationRecurrenceHypotheses
    (method : RelaxedRegularizedNewtonIteration stepMap L) (f : E → ℝ) : Prop where
  /-- The initial least Hessian eigenvalue is positive. -/
  lambda0_pos : 0 < hessianLeastEigenvalue f (method 0)
  /-- The initial cubic-regularization decrement is at most `1 / 4`. -/
  delta0_le_quarter : cubicRegularizationDelta f (method 0) L ≤ (1 / 4 : ℝ)
  /-- The step length is controlled by the gradient norm and least Hessian eigenvalue. -/
  step_norm (k : ℕ) :
      ‖method (k + 1) - method k‖ ≤
        ‖gradient f (method k)‖ / hessianLeastEigenvalue f (method k)
  /-- The least Hessian eigenvalue obeys the one-step lower comparison. -/
  lambda_succ (k : ℕ) :
      hessianLeastEigenvalue f (method (k + 1)) ≥
        hessianLeastEigenvalue f (method k) - L * ‖method (k + 1) - method k‖
  /-- The next gradient norm is bounded by the cubic-model error term. -/
  gradient_succ (k : ℕ) :
      ‖gradient f (method (k + 1))‖ ≤
        ((L + method.regularization k) / 2) * ‖method (k + 1) - method k‖ ^ (2 : ℕ)

/-- Cubic-regularization recurrence hypotheses together with a one-step upper comparison for
the least Hessian eigenvalue along the trajectory. -/
structure HasCubicRegularizationHypotheses
    (method : RelaxedRegularizedNewtonIteration stepMap L) (f : E → ℝ) : Prop
    extends HasCubicRegularizationRecurrenceHypotheses method f where
  /-- The least Hessian eigenvalue obeys the one-step upper comparison coming from the same
  Hessian-Lipschitz control. -/
  lambda_succ_upper (k : ℕ) :
      hessianLeastEigenvalue f (method (k + 1)) ≤
        hessianLeastEigenvalue f (method k) + L * ‖method (k + 1) - method k‖

/-- Assemble the cubic-regularization recurrence hypotheses from initial spectral positivity,
the initial decrement bound `1 / 4`, and the step length, lower Hessian comparison, and
successor gradient estimates at every iterate. -/
def HasCubicRegularizationRecurrenceHypotheses.ofEstimates
    {method : RelaxedRegularizedNewtonIteration stepMap L} {f : E → ℝ}
    (lambda0_pos : 0 < hessianLeastEigenvalue f (method 0))
    (delta0_le_quarter : cubicRegularizationDelta f (method 0) L ≤ (1 / 4 : ℝ))
    (step_norm : ∀ k : ℕ, ‖method (k + 1) - method k‖ ≤
      ‖gradient f (method k)‖ / hessianLeastEigenvalue f (method k))
    (lambda_succ : ∀ k : ℕ, hessianLeastEigenvalue f (method (k + 1)) ≥
      hessianLeastEigenvalue f (method k) - L * ‖method (k + 1) - method k‖)
    (gradient_succ : ∀ k : ℕ, ‖gradient f (method (k + 1))‖ ≤
      ((L + method.regularization k) / 2) * ‖method (k + 1) - method k‖ ^ (2 : ℕ)) :
    method.HasCubicRegularizationRecurrenceHypotheses f where
  lambda0_pos := lambda0_pos
  delta0_le_quarter := delta0_le_quarter
  step_norm := step_norm
  lambda_succ := lambda_succ
  gradient_succ := gradient_succ

/-- Extend the recurrence hypotheses with the one-step upper comparison for the least Hessian
eigenvalue at every iterate. -/
def HasCubicRegularizationHypotheses.ofRecurrence
    {method : RelaxedRegularizedNewtonIteration stepMap L} {f : E → ℝ}
    (recurrence : method.HasCubicRegularizationRecurrenceHypotheses f)
    (lambda_succ_upper : ∀ k : ℕ, hessianLeastEigenvalue f (method (k + 1)) ≤
      hessianLeastEigenvalue f (method k) + L * ‖method (k + 1) - method k‖) :
    method.HasCubicRegularizationHypotheses f where
  toHasCubicRegularizationRecurrenceHypotheses := recurrence
  lambda_succ_upper := lambda_succ_upper

end RelaxedRegularizedNewtonIteration

variable (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
variable (method : RelaxedRegularizedNewtonIteration stepMap L)

/-- At an iterate with positive least Hessian eigenvalue `λ_k`, the step length is bounded
by `(λ_k / L) δ_k`, where `δ_k` is the cubic-regularization decrement. -/
theorem cubicRegularization_step_norm_le_lambda_mul_delta
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) (hLambda_k : 0 < hessianLeastEigenvalue f (method k)) :
    ‖method (k + 1) - method k‖ ≤
      (hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L := by
  have hL : 0 < L := method.L_pos
  have hdelta_k :
      cubicRegularizationDelta f (method k) L =
        L * ‖gradient f (method k)‖ / hessianLeastEigenvalue f (method k) ^ (2 : ℕ) := by
    exact cubicRegularizationDelta_def f (method k) L
  -- Rewrite the raw norm bound exactly into the decrement form used in the recurrence.
  calc
    ‖method (k + 1) - method k‖
        ≤ ‖gradient f (method k)‖ / hessianLeastEigenvalue f (method k) :=
      hmethod.step_norm k
    _ = (hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L := by
      rw [hdelta_k]
      field_simp [hL.ne', hLambda_k.ne']

/-- Under the recurrence hypotheses and `λ_k > 0`, the one-step lower Hessian comparison
gives `(1 - δ_k) λ_k ≤ λ_{k+1}`. -/
theorem cubicRegularization_lambda_succ_ge_one_sub_delta_mul
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) (hLambda_k : 0 < hessianLeastEigenvalue f (method k)) :
    (1 - cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k) ≤
      hessianLeastEigenvalue f (method (k + 1)) := by
  have hL : 0 < L := method.L_pos
  have hstep :=
    cubicRegularization_step_norm_le_lambda_mul_delta
      (L := L) (f := f) (method := method) hmethod k hLambda_k
  have hmul :
      L * ‖method (k + 1) - method k‖ ≤
        L * ((hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L) := by
    exact mul_le_mul_of_nonneg_left hstep hL.le
  have hsub :
      hessianLeastEigenvalue f (method k) - L * ((hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L) ≤
        hessianLeastEigenvalue f (method k) - L * ‖method (k + 1) - method k‖ := by
    exact sub_le_sub_left hmul _
  -- Substitute the rewritten step estimate into the Hessian lower comparison.
  calc
    (1 - cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k)
        =
          hessianLeastEigenvalue f (method k) - L * ((hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L) := by
      field_simp [hL.ne']
    _ ≤ hessianLeastEigenvalue f (method k) - L * ‖method (k + 1) - method k‖ :=
      hsub
    _ ≤ hessianLeastEigenvalue f (method (k + 1)) :=
      hmethod.lambda_succ k

/-- Under the recurrence hypotheses, positivity of the least Hessian eigenvalue and the
quarter bound on the current decrement give `δ_{k+1} ≤ (3 / 2) (δ_k / (1 - δ_k))²`. -/
theorem cubicRegularization_delta_step_le_fraction_of_quarter_bound
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) (hLambda_k : 0 < hessianLeastEigenvalue f (method k))
    (hδk : cubicRegularizationDelta f (method k) L ≤ (1 / 4 : ℝ)) :
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ) := by
  have hL : 0 < L := method.L_pos
  have hd_nonneg : 0 ≤ cubicRegularizationDelta f (method k) L :=
    cubicRegularizationDelta_nonneg (L := L) (f := f) (x := method k) hL.le
  have hone_sub_nonneg : 0 ≤ 1 - cubicRegularizationDelta f (method k) L := by
    linarith
  have hone_sub_pos : 0 < 1 - cubicRegularizationDelta f (method k) L := by
    linarith
  have hLambda_succ_lower :=
    cubicRegularization_lambda_succ_ge_one_sub_delta_mul
      (L := L) (f := f) (method := method) hmethod k hLambda_k
  have hLambda_succ_pos : 0 < hessianLeastEigenvalue f (method (k + 1)) := by
    -- The bootstrap inequality keeps the least Hessian eigenvalue strictly positive.
    exact lt_of_lt_of_le (mul_pos hone_sub_pos hLambda_k) hLambda_succ_lower
  have hreg :
      (L + method.regularization k) / 2 ≤ (3 / 2 : ℝ) * L := by
    have hMk := method.regularization_le_two_mul_L k
    linarith
  have hgrad :
      ‖gradient f (method (k + 1))‖ ≤
        ((3 / 2 : ℝ) * L) * ‖method (k + 1) - method k‖ ^ (2 : ℕ) := by
    -- Replace the variable regularization parameter by the uniform bound `2L`.
    calc
      ‖gradient f (method (k + 1))‖
          ≤ ((L + method.regularization k) / 2) *
              ‖method (k + 1) - method k‖ ^ (2 : ℕ) :=
        hmethod.gradient_succ k
      _ ≤ ((3 / 2 : ℝ) * L) * ‖method (k + 1) - method k‖ ^ (2 : ℕ) := by
        have hsq_nonneg : 0 ≤ ‖method (k + 1) - method k‖ ^ (2 : ℕ) := by
          positivity
        exact mul_le_mul_of_nonneg_right hreg hsq_nonneg
  have hstep :=
    cubicRegularization_step_norm_le_lambda_mul_delta
      (L := L) (f := f) (method := method) hmethod k hLambda_k
  have hstep_scaled :
      L * ‖method (k + 1) - method k‖ ≤
        hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L := by
    have hmul : L * ‖method (k + 1) - method k‖ ≤
        L * ((hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L) := by
      exact mul_le_mul_of_nonneg_left hstep hL.le
    calc
      L * ‖method (k + 1) - method k‖
          ≤ L * ((hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L) :=
        hmul
      _ = hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L := by
        field_simp [hL.ne']
  have hcross_left :
      (L * ‖method (k + 1) - method k‖) * (1 - cubicRegularizationDelta f (method k) L) ≤
        (hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L) * (1 - cubicRegularizationDelta f (method k) L) := by
    exact mul_le_mul_of_nonneg_right hstep_scaled hone_sub_nonneg
  have hcross_right :
      (hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L) * (1 - cubicRegularizationDelta f (method k) L) ≤
        cubicRegularizationDelta f (method k) L * hessianLeastEigenvalue f (method (k + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hLambda_succ_lower hd_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hratio :
      L * ‖method (k + 1) - method k‖ / hessianLeastEigenvalue f (method (k + 1)) ≤
        cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L) := by
    -- Cross-multiplication is legitimate because both denominators are strictly positive.
    exact (div_le_div_iff₀ hLambda_succ_pos hone_sub_pos).2 (hcross_left.trans hcross_right)
  have hratio_nonneg :
      0 ≤ L * ‖method (k + 1) - method k‖ / hessianLeastEigenvalue f (method (k + 1)) := by
    exact div_nonneg (mul_nonneg hL.le (norm_nonneg _)) hLambda_succ_pos.le
  have hratio_rhs_nonneg :
      0 ≤ cubicRegularizationDelta f (method k) L /
        (1 - cubicRegularizationDelta f (method k) L) := by
    exact div_nonneg hd_nonneg hone_sub_nonneg
  have hratio_sq :
      (L * ‖method (k + 1) - method k‖ / hessianLeastEigenvalue f (method (k + 1))) ^ (2 : ℕ) ≤
        (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ) := by
    exact (sq_le_sq₀ hratio_nonneg hratio_rhs_nonneg).2 hratio
  have hdelta_scaled :
      cubicRegularizationDelta f (method (k + 1)) L ≤
        (3 / 2 : ℝ) *
          (L * ‖method (k + 1) - method k‖ /
            hessianLeastEigenvalue f (method (k + 1))) ^ (2 : ℕ) := by
    -- Rewrite the successor decrement so the numerator and denominator can be controlled
    -- separately by the gradient and Hessian estimates.
    have hdelta_succ :
        cubicRegularizationDelta f (method (k + 1)) L =
          L * ‖gradient f (method (k + 1))‖ /
            hessianLeastEigenvalue f (method (k + 1)) ^ (2 : ℕ) := by
      exact cubicRegularizationDelta_def f (method (k + 1)) L
    rw [hdelta_succ]
    calc
      L * ‖gradient f (method (k + 1))‖ / hessianLeastEigenvalue f (method (k + 1)) ^ (2 : ℕ)
          ≤ L * (((3 / 2 : ℝ) * L) * ‖method (k + 1) - method k‖ ^ (2 : ℕ)) /
                hessianLeastEigenvalue f (method (k + 1)) ^ (2 : ℕ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgrad hL.le) (by positivity)
      _ =
          (3 / 2 : ℝ) *
            (L * ‖method (k + 1) - method k‖ /
              hessianLeastEigenvalue f (method (k + 1))) ^ (2 : ℕ) := by
        field_simp [pow_two, hLambda_succ_pos.ne']
  -- The scaled step ratio is now exactly the fractional recurrence.
  calc
    cubicRegularizationDelta f (method (k + 1)) L
        ≤
          (3 / 2 : ℝ) *
            (L * ‖method (k + 1) - method k‖ /
              hessianLeastEigenvalue f (method (k + 1))) ^ (2 : ℕ) :=
      hdelta_scaled
    _ ≤
      (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hratio_sq (by norm_num)

/-- The recurrence hypotheses propagate strict positivity of the least Hessian eigenvalue
and the upper bound `1 / 4` on the decrement along the trajectory. -/
theorem cubicRegularization_bootstrap_invariant
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    ∀ k : ℕ, 0 < hessianLeastEigenvalue f (method k) ∧ cubicRegularizationDelta f (method k) L ≤
      (1 / 4 : ℝ) := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate satisfies the bootstrap assumptions by hypothesis.
      exact ⟨hmethod.lambda0_pos, hmethod.delta0_le_quarter⟩
  | succ k ih =>
      rcases ih with ⟨hLambda_k, hδk⟩
      have hd_nonneg : 0 ≤ cubicRegularizationDelta f (method k) L :=
        cubicRegularizationDelta_nonneg (L := L) (f := f) (x := method k) (method.L_pos.le)
      have hone_sub_pos : 0 < 1 - cubicRegularizationDelta f (method k) L := by
        linarith
      have hLambda_succ_lower :=
        cubicRegularization_lambda_succ_ge_one_sub_delta_mul
          (L := L) (f := f) (method := method) hmethod k hLambda_k
      have hLambda_succ : 0 < hessianLeastEigenvalue f (method (k + 1)) := by
        -- Positivity propagates because the comparison factor `1 - δ_k` stays positive.
        exact lt_of_lt_of_le (mul_pos hone_sub_pos hLambda_k) hLambda_succ_lower
      have hfraction :=
        cubicRegularization_delta_step_le_fraction_of_quarter_bound
          (L := L) (f := f) (method := method) hmethod k hLambda_k hδk
      have hcoeff :
          (3 / 2 : ℝ) / (1 - cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) ≤ (8 / 3 : ℝ) := by
        have hmain :
            (3 / 2 : ℝ) ≤ (8 / 3 : ℝ) * (1 - cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
          have hthree : (3 / 4 : ℝ) ≤ 1 - cubicRegularizationDelta f (method k) L := by
            linarith only [hδk]
          have hsq := (sq_le_sq₀ (show (0 : ℝ) ≤ 3 / 4 by norm_num) hone_sub_pos.le).2 hthree
          nlinarith only [hsq]
        exact (div_le_iff₀ (pow_pos hone_sub_pos 2)).2 hmain
      have hquadratic : cubicRegularizationDelta f (method (k + 1)) L ≤
        (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
        -- Under `δ_k ≤ 1 / 4`, the fractional factor is bounded by `16 / 9`.
        calc
          cubicRegularizationDelta f (method (k + 1)) L ≤
            (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ) :=
            hfraction
          _ =
            ((3 / 2 : ℝ) / (1 - cubicRegularizationDelta f (method k) L) ^ (2 : ℕ)) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
            field_simp [pow_two, hone_sub_pos.ne']
          _ ≤ (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      have hlinear : cubicRegularizationDelta f (method (k + 1)) L ≤
        (2 / 3 : ℝ) * cubicRegularizationDelta f (method k) L := by
        -- The bootstrap bound turns the quadratic recurrence into the linear one.
        have hbound : (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) ≤
          (2 / 3 : ℝ) * cubicRegularizationDelta f (method k) L := by
          have hmul := mul_le_mul_of_nonneg_right hδk hd_nonneg
          nlinarith only [hmul]
        exact hquadratic.trans hbound
      have hδsucc : cubicRegularizationDelta f (method (k + 1)) L ≤ (1 / 4 : ℝ) := by
        linarith
      exact ⟨hLambda_succ, hδsucc⟩

/-- The least Hessian eigenvalue remains positive at every iterate of a relaxed
cubic-regularized Newton trajectory satisfying the initial and one-step recurrence hypotheses. -/
-- Proof sketch: argue by induction on `k`. The step estimate bounds `‖x_{k+1} - x_k‖` by
-- `λ_min(∇² f (x_k)) δ_k / L`; combining this with the Hessian Lipschitz lower bound gives
-- `λ_min(∇² f (x_{k+1})) ≥ (1 - δ_k) λ_min(∇² f (x_k)) > 0`.
theorem cubicRegularization_hessianLeastEigenvalue_pos
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) :
    0 < hessianLeastEigenvalue f (method k) := by
  -- Read off positivity from the first component of the bootstrap invariant.
  exact (cubicRegularization_bootstrap_invariant
    (L := L) (f := f) (method := method) hmethod k).1

/-- Under the cubic-regularization recurrence hypotheses, the decrement satisfies
`δ_{k+1} ≤ (3 / 2) (δ_k / (1 - δ_k))²` at every index. -/
-- Proof sketch: use the gradient estimate together with
-- `method.regularization k ≤ 2L`, and rewrite the step-length bound in terms of the decrement
-- `δ_k`.
theorem cubicRegularization_delta_step_le_fraction
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) :
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ) := by
  rcases cubicRegularization_bootstrap_invariant
      (L := L) (f := f) (method := method) hmethod k with
    ⟨hLambda_k, hδk⟩
  -- The fractional recurrence holds once the bootstrap hypotheses at step `k` are known.
  exact cubicRegularization_delta_step_le_fraction_of_quarter_bound
    (L := L) (f := f) (method := method) hmethod k hLambda_k hδk

/-- Under the cubic-regularization recurrence hypotheses, the decrement satisfies the
quadratic estimate `δ_{k+1} ≤ (8 / 3) δ_k²` at every index. -/
-- Proof sketch: combine the first one-step estimate from
-- `cubicRegularization_delta_step_le_fraction` with the bootstrap bound `δ_k ≤ 1 / 4`.
theorem cubicRegularization_delta_step_le_quadratic
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) :
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
  have hδk :=
    (cubicRegularization_bootstrap_invariant
      (L := L) (f := f) (method := method) hmethod k).2
  have hone_sub_pos : 0 < 1 - cubicRegularizationDelta f (method k) L := by
    linarith
  have hcoeff :
      (3 / 2 : ℝ) / (1 - cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) ≤ (8 / 3 : ℝ) := by
    have hmain : (3 / 2 : ℝ) ≤ (8 / 3 : ℝ) * (1 - cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
      have hthree : (3 / 4 : ℝ) ≤ 1 - cubicRegularizationDelta f (method k) L := by
        linarith only [hδk]
      have hsq := (sq_le_sq₀ (show (0 : ℝ) ≤ 3 / 4 by norm_num) hone_sub_pos.le).2 hthree
      nlinarith only [hsq]
    exact (div_le_iff₀ (pow_pos hone_sub_pos 2)).2 hmain
  -- Bound the denominator factor `(1 - δ_k)⁻²` by `16 / 9`.
  calc
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ) :=
      cubicRegularization_delta_step_le_fraction
        (L := L) (f := f) (method := method) hmethod k
    _ =
      ((3 / 2 : ℝ) / (1 - cubicRegularizationDelta f (method k) L) ^ (2 : ℕ)) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
      field_simp [pow_two, hone_sub_pos.ne']
    _ ≤ (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- Under the cubic-regularization recurrence hypotheses, the decrement satisfies the
linear estimate `δ_{k+1} ≤ (2 / 3) δ_k` at every index. -/
-- Proof sketch: combine the quadratic estimate
-- `cubicRegularization_delta_step_le_quadratic` with the bootstrap bound `δ_k ≤ 1 / 4`.
theorem cubicRegularization_delta_step_le_linear
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) :
    cubicRegularizationDelta f (method (k + 1)) L ≤ (2 / 3 : ℝ) * cubicRegularizationDelta f (method k) L := by
  have hδk :=
    (cubicRegularization_bootstrap_invariant
      (L := L) (f := f) (method := method) hmethod k).2
  have hd_nonneg : 0 ≤ cubicRegularizationDelta f (method k) L :=
    cubicRegularizationDelta_nonneg (L := L) (f := f) (x := method k) (method.L_pos.le)
  have hbound : (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ) ≤
    (2 / 3 : ℝ) * cubicRegularizationDelta f (method k) L := by
    have hmul := mul_le_mul_of_nonneg_right hδk hd_nonneg
    nlinarith only [hmul]
  -- The quadratic decay strengthens to linear decay on the bootstrap interval `δ_k ≤ 1 / 4`.
  exact (cubicRegularization_delta_step_le_quadratic
    (L := L) (f := f) (method := method) hmethod k).trans hbound

/-- Under the cubic-regularization recurrence hypotheses, the decrement admits the
geometric majorant `δ_k ≤ δ₀ (2 / 3)^k`. -/
theorem cubicRegularization_delta_le_initial_mul_two_thirds_pow
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    ∀ k : ℕ, cubicRegularizationDelta f (method k) L ≤
      cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k := by
  intro k
  simpa only [mul_comm ((2 / 3 : ℝ) ^ k)] using
    (le_geom (u := fun j ↦ cubicRegularizationDelta f (method j) L)
      (c := (2 / 3 : ℝ)) (by norm_num) k
      (fun j _ ↦ cubicRegularization_delta_step_le_linear L f method hmethod j))

/-- The cubic-regularization recurrence hypotheses give an eventual superlinear error
bound on the decrement with coefficient `8 / 3`, lag zero, and starting index zero. -/
-- Proof sketch: apply `cubicRegularization_delta_step_le_quadratic` and package the same
-- constant `8 / 3` into the error-bound predicate with zero lag and starting index.
theorem cubicRegularization_delta_hasEventuallySuperlinearErrorBound
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    HasEventuallySuperlinearErrorBound (fun k : ℕ ↦ cubicRegularizationDelta f (method k) L) 0 (8 / 3 : ℝ) 0 := by
  -- Package the already proved quadratic recurrence into the canonical owner at lag `0`.
  exact HasEventuallySuperlinearErrorBound.of_quadratic_bound
    (fun k ↦ cubicRegularization_delta_step_le_quadratic
      (L := L) (f := f) (method := method) hmethod k)

/-- The cubic-regularization recurrence hypotheses give a quadratic decrement recurrence
with a positive coefficient, lag zero, and starting index zero. -/
theorem cubicRegularization_delta_seq_has_quadratic_rate
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    ∃ c > 0, HasEventuallySuperlinearErrorBound (fun k : ℕ ↦ cubicRegularizationDelta f (method k) L) 0 c 0 :=
  ⟨8 / 3, by norm_num,
    cubicRegularization_delta_hasEventuallySuperlinearErrorBound L f method hmethod⟩

/-- The decrement is summable under the cubic-regularization recurrence hypotheses by
comparison with a geometric series of ratio `2 / 3`. -/
-- Proof sketch: the estimate `δ_{k+1} ≤ (2 / 3) δ_k` from
-- `cubicRegularization_delta_step_le_linear` compares the decrement sequence with the geometric
-- series of ratio `2 / 3`, which is summable.
theorem cubicRegularization_delta_seq_summable
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    Summable (fun k : ℕ ↦ cubicRegularizationDelta f (method k) L) := by
  have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) :=
    summable_geometric_of_abs_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have hmajor :
      Summable (fun k : ℕ ↦ cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k) :=
    hgeom.mul_left _
  -- Compare the decrement sequence with its geometric majorant.
  refine Summable.of_nonneg_of_le ?_ ?_ hmajor
  · intro k
    exact cubicRegularizationDelta_nonneg
      (L := L) (f := f) (x := method k) (method.L_pos.le)
  · intro k
    exact cubicRegularization_delta_le_initial_mul_two_thirds_pow
      (L := L) (f := f) (method := method) hmethod k

/-- Under the cubic-regularization recurrence hypotheses, the geometric decrement bound
gives a total decrement at most three times its initial value. -/
private theorem tsum_cubicRegularization_delta_seq_le_three_mul_initial
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    (∑' k, cubicRegularizationDelta f (method k) L) ≤
      cubicRegularizationDelta f (method 0) L * 3 := by
  have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) :=
    summable_geometric_of_abs_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have hmajor :
      Summable (fun k : ℕ ↦ cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k) :=
    hgeom.mul_left _
  have hsum_le :
      (∑' k, cubicRegularizationDelta f (method k) L) ≤
        ∑' k, cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k := by
    exact (cubicRegularization_delta_seq_summable
      (L := L) (f := f) (method := method) hmethod).tsum_le_tsum
        (fun k ↦ cubicRegularization_delta_le_initial_mul_two_thirds_pow
          (L := L) (f := f) (method := method) hmethod k)
        hmajor
  have hmajor_tsum :
      (∑' k, cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k) =
        cubicRegularizationDelta f (method 0) L * 3 := by
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (r := (2 / 3 : ℝ)) (by norm_num)]
    norm_num
  -- Evaluate the geometric series.
  calc
    (∑' k, cubicRegularizationDelta f (method k) L) ≤
      ∑' k, cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k :=
      hsum_le
    _ = cubicRegularizationDelta f (method 0) L * 3 := hmajor_tsum

/-- Under the cubic-regularization recurrence hypotheses, the total decrement is at most
`1 - δ₀`. Geometric decay bounds the series by `3 δ₀`, and `δ₀ ≤ 1 / 4`. -/
-- Proof sketch: use the geometric decay `δ_{k+1} ≤ (2 / 3) δ_k` from
-- `cubicRegularization_delta_step_le_linear` to compare the series with
-- `δ₀ * ∑ (2 / 3)^k = 3 δ₀`, and then use `δ₀ ≤ 1 / 4` to conclude `3 δ₀ ≤ 1 - δ₀`.
theorem tsum_cubicRegularization_delta_seq_le_one_sub_initial
    (hmethod : method.HasCubicRegularizationRecurrenceHypotheses f) :
    (∑' k, cubicRegularizationDelta f (method k) L) ≤ 1 - cubicRegularizationDelta f (method 0) L := by
  have hsum := tsum_cubicRegularization_delta_seq_le_three_mul_initial L f method hmethod
  linarith only [hsum, hmethod.delta0_le_quarter]

/-- Under the cubic-regularization hypotheses, the next least Hessian eigenvalue is at most
`(1 + δₖ) λₖ`, by the upper Hessian comparison and the decrement bound on step length. -/
theorem cubicRegularization_lambda_succ_le_one_add_delta_mul
    (hmethod : method.HasCubicRegularizationHypotheses f)
    (k : ℕ) :
    hessianLeastEigenvalue f (method (k + 1)) ≤
      (1 + cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k) := by
  have hL : 0 < L := method.L_pos
  have hrec := hmethod.toHasCubicRegularizationRecurrenceHypotheses
  have hLambda_k :=
    cubicRegularization_hessianLeastEigenvalue_pos
      (L := L) (f := f) (method := method) hrec k
  have hstep :=
    cubicRegularization_step_norm_le_lambda_mul_delta
      (L := L) (f := f) (method := method) hrec k hLambda_k
  have hmul :
      L * ‖method (k + 1) - method k‖ ≤
        hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L := by
    -- Rewrite the step-length estimate in terms of the cubic-regularization decrement.
    calc
      L * ‖method (k + 1) - method k‖
          ≤ L * ((hessianLeastEigenvalue f (method k) / L) *
            cubicRegularizationDelta f (method k) L) := by
        exact mul_le_mul_of_nonneg_left hstep hL.le
      _ = hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L := by
        field_simp [hL.ne']
  -- Substitute the step-length control into the upper Hessian Lipschitz comparison.
  calc
    hessianLeastEigenvalue f (method (k + 1))
        ≤ hessianLeastEigenvalue f (method k) + L * ‖method (k + 1) - method k‖ :=
      hmethod.lambda_succ_upper k
    _ ≤ hessianLeastEigenvalue f (method k) +
        hessianLeastEigenvalue f (method k) * cubicRegularizationDelta f (method k) L := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_right hmul (hessianLeastEigenvalue f (method k))
    _ = (1 + cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k) := by
      ring

/-- Under the cubic-regularization hypotheses, iterating the one-step comparisons bounds the
least Hessian eigenvalue at index `k` between its initial value times the products of
`1 - δᵢ` and `1 + δᵢ`, respectively, over `i < k`. -/
theorem RelaxedRegularizedNewtonIteration.hessianLeastEigenvalue_partialProduct_bounds
    (hmethod : method.HasCubicRegularizationHypotheses f)
    (k : ℕ) :
    (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L) *
        hessianLeastEigenvalue f (method 0) ≤ hessianLeastEigenvalue f (method k) ∧
      hessianLeastEigenvalue f (method k) ≤
        (Finset.prod (Finset.range k) fun i ↦ 1 + cubicRegularizationDelta f (method i) L) *
          hessianLeastEigenvalue f (method 0) := by
  induction k with
  | zero =>
      -- At the initial index both finite products are empty, so the bounds are exact.
      simp
  | succ k ih =>
      rcases ih with ⟨hlower, hupper⟩
      have hrec := hmethod.toHasCubicRegularizationRecurrenceHypotheses
      have hLambda_k :=
        cubicRegularization_hessianLeastEigenvalue_pos
          (L := L) (f := f) (method := method) hrec k
      have hd_nonneg :
          0 ≤ cubicRegularizationDelta f (method k) L :=
        cubicRegularizationDelta_nonneg
          (L := L) (f := f) (x := method k) method.L_pos.le
      have hone_sub_nonneg : 0 ≤ 1 - cubicRegularizationDelta f (method k) L := by
        have hδk :=
          (cubicRegularization_bootstrap_invariant
            (L := L) (f := f) (method := method) hrec k).2
        linarith
      have hone_add_nonneg : 0 ≤ 1 + cubicRegularizationDelta f (method k) L := by
        linarith
      have hstep_lower :=
        cubicRegularization_lambda_succ_ge_one_sub_delta_mul
          (L := L) (f := f) (method := method) hrec k hLambda_k
      have hstep_upper :=
        cubicRegularization_lambda_succ_le_one_add_delta_mul
          (L := L) (f := f) (method := method) hmethod k
      constructor
      · -- Multiply the inductive lower bound by `1 - δ_k` and then apply the next-step estimate.
        calc
          (Finset.prod (Finset.range (k + 1)) fun i ↦
            1 - cubicRegularizationDelta f (method i) L) * hessianLeastEigenvalue f (method 0)
              = (1 - cubicRegularizationDelta f (method k) L) *
                  ((Finset.prod (Finset.range k) fun i ↦
                    1 - cubicRegularizationDelta f (method i) L) *
                    hessianLeastEigenvalue f (method 0)) := by
            rw [Finset.prod_range_succ]
            ring
          _ ≤ (1 - cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k) := by
            exact mul_le_mul_of_nonneg_left hlower hone_sub_nonneg
          _ ≤ hessianLeastEigenvalue f (method (k + 1)) :=
            hstep_lower
      · -- Multiply the inductive upper bound by `1 + δ_k` and absorb the one-step upper estimate.
        calc
          hessianLeastEigenvalue f (method (k + 1))
              ≤ (1 + cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k) :=
            hstep_upper
          _ ≤ (1 + cubicRegularizationDelta f (method k) L) *
                ((Finset.prod (Finset.range k) fun i ↦
                  1 + cubicRegularizationDelta f (method i) L) *
                  hessianLeastEigenvalue f (method 0)) := by
            exact mul_le_mul_of_nonneg_left hupper hone_add_nonneg
          _ = (Finset.prod (Finset.range (k + 1)) fun i ↦ 1 + cubicRegularizationDelta f (method i) L) *
                hessianLeastEigenvalue f (method 0) := by
            rw [Finset.prod_range_succ]
            ring

/-- Under the cubic-regularization hypotheses, the total decrement is at most `3 / 4`.
The geometric majorant of ratio `2 / 3` bounds the sum by three times the initial decrement. -/
theorem RelaxedRegularizedNewtonIteration.tsum_delta_le_three_quarters
    (hmethod : method.HasCubicRegularizationHypotheses f) :
    (∑' k, cubicRegularizationDelta f (method k) L) ≤ (3 / 4 : ℝ) := by
  have hsum := tsum_cubicRegularization_delta_seq_le_three_mul_initial L f method
    hmethod.toHasCubicRegularizationRecurrenceHypotheses
  linarith only [hsum, hmethod.delta0_le_quarter]

/-- Under the cubic-regularization hypotheses, the product of the upper factors `1 + δᵢ`
over `i < k` is at most `exp (3 / 4)`, using the exponential of the finite decrement sum. -/
theorem RelaxedRegularizedNewtonIteration.partialProduct_one_add_delta_le_exp
    (hmethod : method.HasCubicRegularizationHypotheses f)
    (k : ℕ) :
    (Finset.prod (Finset.range k) fun i ↦ 1 + cubicRegularizationDelta f (method i) L) ≤
      Real.exp (3 / 4 : ℝ) := by
  have hrec := hmethod.toHasCubicRegularizationRecurrenceHypotheses
  have hsum_le_tsum :
      Finset.sum (Finset.range k) (fun i ↦ cubicRegularizationDelta f (method i) L) ≤
        ∑' i, cubicRegularizationDelta f (method i) L := by
    exact (cubicRegularization_delta_seq_summable
      (L := L) (f := f) (method := method) hrec).sum_le_tsum
        (Finset.range k)
        (fun i _ ↦ cubicRegularizationDelta_nonneg
          (L := L) (f := f) (x := method i) method.L_pos.le)
  -- Compare the finite product with the exponential of the finite sum and then with the total sum.
  calc
    Finset.prod (Finset.range k) (fun i ↦ 1 + cubicRegularizationDelta f (method i) L)
        ≤ Real.exp (Finset.sum (Finset.range k) fun i ↦ cubicRegularizationDelta f (method i) L) := by
      exact Real.prod_one_add_le_exp_sum _ (fun i ↦
        cubicRegularizationDelta_nonneg
          (L := L) (f := f) (x := method i) method.L_pos.le)
    _ ≤ Real.exp (∑' i, cubicRegularizationDelta f (method i) L) := by
      exact Real.exp_le_exp_of_le hsum_le_tsum
    _ ≤ Real.exp (3 / 4 : ℝ) := by
      exact Real.exp_le_exp_of_le <|
        RelaxedRegularizedNewtonIteration.tsum_delta_le_three_quarters
          (L := L) (f := f) (method := method) hmethod

/-- Under the cubic-regularization hypotheses, the product of the lower factors `1 - δᵢ`
over `i < k` is at least `exp (-1)`. The bounds `δᵢ ≤ 1 / 4` and
`1 - (1 - δᵢ)⁻¹ ≤ log (1 - δᵢ)` control the logarithm of the product. -/
theorem RelaxedRegularizedNewtonIteration.exp_le_partialProduct_one_sub_delta
    (hmethod : method.HasCubicRegularizationHypotheses f)
    (k : ℕ) :
    Real.exp (-1 : ℝ) ≤
      (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L) := by
  have hrec := hmethod.toHasCubicRegularizationRecurrenceHypotheses
  have hsum_le_tsum :
      Finset.sum (Finset.range k) (fun i ↦ cubicRegularizationDelta f (method i) L) ≤
        ∑' i, cubicRegularizationDelta f (method i) L := by
    exact (cubicRegularization_delta_seq_summable
      (L := L) (f := f) (method := method) hrec).sum_le_tsum
        (Finset.range k)
        (fun i _ ↦ cubicRegularizationDelta_nonneg
          (L := L) (f := f) (x := method i) method.L_pos.le)
  have hone_sub_pos (i : ℕ) : 0 < 1 - cubicRegularizationDelta f (method i) L := by
    have hδi :=
      (cubicRegularization_bootstrap_invariant
        (L := L) (f := f) (method := method) hrec i).2
    linarith
  have hratio_bound (i : ℕ) :
      cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L) ≤
        (4 / 3 : ℝ) * cubicRegularizationDelta f (method i) L := by
    have hd_nonneg :
        0 ≤ cubicRegularizationDelta f (method i) L :=
      cubicRegularizationDelta_nonneg
        (L := L) (f := f) (x := method i) method.L_pos.le
    have hδi :=
      (cubicRegularization_bootstrap_invariant
        (L := L) (f := f) (method := method) hrec i).2
    have hdenom_ge : (3 / 4 : ℝ) ≤ 1 - cubicRegularizationDelta f (method i) L := by
      linarith
    have hinv_le : (1 - cubicRegularizationDelta f (method i) L)⁻¹ ≤ (4 / 3 : ℝ) := by
      have hthree_fourths_pos : 0 < (3 / 4 : ℝ) := by
        norm_num
      simpa [one_div] using
        (one_div_le_one_div_of_le hthree_fourths_pos hdenom_ge)
    -- The bootstrap interval turns the reciprocal factor into the uniform constant `4 / 3`.
    calc
      cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L) =
          cubicRegularizationDelta f (method i) L * (1 - cubicRegularizationDelta f (method i) L)⁻¹ := by
        rw [div_eq_mul_inv]
      _ ≤ cubicRegularizationDelta f (method i) L * (4 / 3 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hinv_le hd_nonneg
      _ = (4 / 3 : ℝ) * cubicRegularizationDelta f (method i) L := by
        ring
  have hsum_ratio_le_one :
      Finset.sum (Finset.range k) (fun i ↦
        cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L)) ≤ (1 : ℝ) := by
    calc
      Finset.sum (Finset.range k) (fun i ↦
        cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L))
          ≤ Finset.sum (Finset.range k) (fun i ↦ (4 / 3 : ℝ) * cubicRegularizationDelta f (method i) L) := by
        exact Finset.sum_le_sum (fun i _ ↦ hratio_bound i)
      _ = (4 / 3 : ℝ) * Finset.sum (Finset.range k) (fun i ↦ cubicRegularizationDelta f (method i) L) := by
        rw [Finset.mul_sum]
      _ ≤ (4 / 3 : ℝ) * ∑' i, cubicRegularizationDelta f (method i) L := by
        exact mul_le_mul_of_nonneg_left hsum_le_tsum (by norm_num)
      _ ≤ (4 / 3 : ℝ) * (3 / 4 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (RelaxedRegularizedNewtonIteration.tsum_delta_le_three_quarters
            (L := L) (f := f) (method := method) hmethod)
          (by norm_num)
      _ = 1 := by
        norm_num
  have hsum_log_lower :
      -(Finset.sum (Finset.range k) fun i ↦
        cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L))
        ≤ Finset.sum (Finset.range k) (fun i ↦ Real.log (1 - cubicRegularizationDelta f (method i) L)) := by
    -- Sum the pointwise logarithmic lower bounds coming from `1 - x⁻¹ ≤ log x`.
    have hsum_neg_le :
        Finset.sum (Finset.range k) (fun i ↦
          -(cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L)))
          ≤ Finset.sum (Finset.range k) (fun i ↦ Real.log (1 - cubicRegularizationDelta f (method i) L)) := by
      exact Finset.sum_le_sum (fun i _ ↦ by
        have hterm :
            -(cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L)) ≤
              Real.log (1 - cubicRegularizationDelta f (method i) L) := by
          have hlog :=
            Real.one_sub_inv_le_log_of_pos (hone_sub_pos i)
          have hrewrite :
              1 - (1 - cubicRegularizationDelta f (method i) L)⁻¹ =
                -(cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L)) := by
            have hne : 1 - cubicRegularizationDelta f (method i) L ≠ 0 := (hone_sub_pos i).ne'
            field_simp [hne]
            ring
          exact hrewrite ▸ hlog
        exact hterm)
    simpa [Finset.sum_neg_distrib] using hsum_neg_le
  have hprod_pos :
      0 < Finset.prod (Finset.range k) (fun i ↦ 1 - cubicRegularizationDelta f (method i) L) := by
    exact Finset.prod_pos (fun i _ ↦ hone_sub_pos i)
  have hlog_prod_lower :
      -1 ≤ Real.log (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L) := by
    calc
      -1 ≤ -(Finset.sum (Finset.range k) fun i ↦
          cubicRegularizationDelta f (method i) L / (1 - cubicRegularizationDelta f (method i) L)) := by
        nlinarith [hsum_ratio_le_one]
      _ ≤ Finset.sum (Finset.range k) (fun i ↦ Real.log (1 - cubicRegularizationDelta f (method i) L)) :=
        hsum_log_lower
      _ = Real.log (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L) := by
        symm
        exact Real.log_prod (fun i hi ↦ (hone_sub_pos i).ne')
  -- Exponentiate the logarithmic lower bound to recover the scalar product estimate.
  calc
    Real.exp (-1 : ℝ) ≤
        Real.exp (Real.log (Finset.prod (Finset.range k) fun i ↦
          1 - cubicRegularizationDelta f (method i) L)) := by
      exact Real.exp_le_exp_of_le hlog_prod_lower
    _ = Finset.prod (Finset.range k) (fun i ↦ 1 - cubicRegularizationDelta f (method i) L) := by
      rw [Real.exp_log hprod_pos]

/-- Under the cubic-regularization hypotheses, the least Hessian eigenvalue at each relaxed
regularized Newton iterate is between `exp (-1)` and `exp (3 / 4)` times its initial value. -/
-- The step-length bound turns the two one-step Hessian comparisons into factors
-- `1 - δᵢ` and `1 + δᵢ`. The lower product is estimated by summing logarithms,
-- and the upper product is bounded by the exponential of the decrement sum.
theorem cubicRegularization_hessianLeastEigenvalue_bounds
    (hmethod : method.HasCubicRegularizationHypotheses f) (k : ℕ) :
    Real.exp (-1 : ℝ) * hessianLeastEigenvalue f (method 0) ≤ hessianLeastEigenvalue f (method k) ∧
      hessianLeastEigenvalue f (method k) ≤ Real.exp (3 / 4 : ℝ) * hessianLeastEigenvalue f (method 0) := by
  have hLambda0 := hmethod.lambda0_pos
  rcases RelaxedRegularizedNewtonIteration.hessianLeastEigenvalue_partialProduct_bounds
      (L := L) (f := f) (method := method) hmethod k with
    ⟨hlower, hupper⟩
  constructor
  · -- Control the lower product by `exp (-1)` and then transport it to the least eigenvalue.
    calc
      Real.exp (-1 : ℝ) * hessianLeastEigenvalue f (method 0)
          ≤ (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L) *
              hessianLeastEigenvalue f (method 0) := by
        exact mul_le_mul_of_nonneg_right
          (RelaxedRegularizedNewtonIteration.exp_le_partialProduct_one_sub_delta
            (L := L) (f := f) (method := method) hmethod k)
          hLambda0.le
      _ ≤ hessianLeastEigenvalue f (method k) :=
        hlower
  · -- Control the upper product by `exp (3 / 4)` and then transport it to the least eigenvalue.
    calc
      hessianLeastEigenvalue f (method k)
          ≤ (Finset.prod (Finset.range k) fun i ↦ 1 + cubicRegularizationDelta f (method i) L) *
              hessianLeastEigenvalue f (method 0) :=
        hupper
      _ ≤ Real.exp (3 / 4 : ℝ) * hessianLeastEigenvalue f (method 0) := by
        exact mul_le_mul_of_nonneg_right
          (RelaxedRegularizedNewtonIteration.partialProduct_one_add_delta_le_exp
            (L := L) (f := f) (method := method) hmethod k)
          hLambda0.le
