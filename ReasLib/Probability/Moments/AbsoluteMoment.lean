/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Moments.Basic

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Absolute moments

The absolute moment of order `k` is the expectation of `|X|^k`. For a nonnegative
random variable it agrees with the ordinary moment. On a real probability measure,
integrability of `exp |h * x|` for nonzero `h` gives integrability of all absolute
powers and convergence to zero of the absolute moments scaled by `|h|^n / n!`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory Topology

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The kth absolute moment of a real random variable is the kth moment of its absolute value. -/
@[expose] def absoluteMoment (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) : ℝ :=
  moment (fun ω ↦ |X ω|) k μ

/-- The kth absolute moment is the expectation of `|X|^k`. -/
theorem absoluteMoment_eq_expectation_abs_pow (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) :
    absoluteMoment X k μ = μ[fun ω ↦ |X ω| ^ k] := by
  simp [absoluteMoment, moment_def]

omit [MeasurableSpace Ω] in
/-- Under pointwise nonnegativity, absolute powers coincide with
ordinary powers. -/
private theorem abs_pow_eq_pow_of_nonneg {Z : Ω → ℝ}
    (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (n : ℕ) :
    (fun ω ↦ |Z ω| ^ n) = fun ω ↦ Z ω ^ n := by
  funext ω
  rw [abs_of_nonneg (hZ_nonneg ω)]

/-- Under pointwise nonnegativity, integrability of absolute powers is
the same as integrability of ordinary powers. -/
theorem integrable_abs_pow_iff_of_nonneg
    {P : Measure Ω} {Z : Ω → ℝ} (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (n : ℕ) :
    Integrable (fun ω ↦ |Z ω| ^ n) P ↔ Integrable (fun ω ↦ Z ω ^ n) P := by
  rw [abs_pow_eq_pow_of_nonneg hZ_nonneg n]

/-- Under pointwise nonnegativity, absolute moments are the ordinary
moments. -/
theorem moment_abs_eq_of_nonneg
    {P : Measure Ω} {Z : Ω → ℝ} (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (n : ℕ) :
    moment (fun ω ↦ |Z ω|) n P = moment Z n P := by
  change (∫ ω, |Z ω| ^ n ∂P) = ∫ ω, Z ω ^ n ∂P
  rw [abs_pow_eq_pow_of_nonneg hZ_nonneg n]

section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For nonzero `h`, integrability of `exp |h * x|` against a real probability measure gives
integrability of every absolute power and decay of the factorial-scaled absolute moments
`|h|^n E[|X|^n] / n!`. -/
theorem integrable_abs_pow_and_tendsto_scaled_moment_of_exp_abs (h : ℝ) (hh : h ≠ 0)
    (h_exp : Integrable (fun x : ℝ ↦ Real.exp |h * x|) μ) :
    (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ) ∧
      Filter.Tendsto (fun n : ℕ ↦ |h| ^ n * (∫ x, |x| ^ n ∂μ) / n.factorial) Filter.atTop
        (𝓝 0) := by
  have hExpPos : Integrable (fun x : ℝ ↦ Real.exp (h * x)) μ := by
    -- Proof comment: `exp (h x)` is pointwise bounded by `exp |h x|`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_abs_self (h * x))
  have hExpNeg : Integrable (fun x : ℝ ↦ Real.exp (-h * x)) μ := by
    -- Proof comment: the same majorant also controls the negative phase.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa only [neg_mul, abs_neg] using Real.exp_le_exp.mpr (le_abs_self (-h * x))
  have h_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ := by
    -- Proof comment: invoke mathlib's moment-existence theorem once both exponential sides are
    -- integrable.
    intro n
    simpa using
      (ProbabilityTheory.integrable_pow_abs_of_integrable_exp_mul
        (μ := μ) (X := id) hh hExpPos hExpNeg n)
  have hF_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ ∫ x, |h * x| ^ n / n.factorial ∂μ) Filter.atTop (𝓝 0) := by
    -- Proof comment: dominated convergence applies to `|h x|^n / n!`, dominated by `exp |h x|`.
    simpa using
      (MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := μ) (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := fun x : ℝ ↦ Real.exp |h * x|)
        (F := fun n x ↦ |h * x| ^ n / n.factorial)
        (fun n ↦ by fun_prop) h_exp
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity : 0 ≤ |h * x| ^ n / n.factorial)]
          exact Real.pow_div_factorial_le_exp (x := |h * x|) (abs_nonneg _) n)
        (Filter.Eventually.of_forall fun x ↦ by
          simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (|h * x| : ℝ))))
  refine ⟨h_moments, ?_⟩
  -- Proof comment: rewrite the dominated-convergence limit into the target moment-growth
  -- expression using `|h * x|^n = |h|^n |x|^n`.
  have hSeqEq :
      (fun n : ℕ ↦ ∫ x, (|h| * |x|) ^ n / n.factorial ∂μ) =
        fun n : ℕ ↦ |h| ^ n * (∫ x, |x| ^ n ∂μ) / n.factorial := by
    funext n
    calc
      ∫ x, (|h| * |x|) ^ n / n.factorial ∂μ = ∫ x, (|h| ^ n / n.factorial) * |x| ^ n ∂μ := by
        congr with x
        rw [mul_pow, div_eq_mul_inv]
        ring
      _ = |h| ^ n * (∫ x, |x| ^ n ∂μ) / n.factorial := by
        rw [integral_const_mul]
        ring
  simpa only [abs_mul, hSeqEq] using hF_tendsto

end

end ProbabilityTheory
