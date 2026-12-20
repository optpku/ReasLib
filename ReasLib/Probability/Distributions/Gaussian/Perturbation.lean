/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Vanishing Gaussian perturbations

Chebyshev's inequality bounds the probability that the absolute value of a
centered Gaussian of variance `v` exceeds a positive threshold `ε` by
`v / ε²`. In particular, centered Gaussian perturbations of variance
`1 / (n + 1)` converge to zero in probability. Adding these perturbations
preserves and reflects convergence in distribution to the same limit.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

public section

open Filter MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a centered Gaussian random variable of variance `v`, the probability that its norm
is at least `ε > 0` is bounded by `v / ε ^ 2`. -/
theorem HasLaw.measure_norm_ge_le_gaussianReal {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ ‖Z ω‖} ≤ ENNReal.ofReal ((v : ℝ) / ε ^ 2) := by
  have h_mean : P[Z] = 0 := by simpa using hZ.integral_eq
  have h_var : Var[Z; P] = v := by simpa using hZ.variance_eq
  simpa [h_mean, h_var, Real.norm_eq_abs] using
    meas_ge_le_variance_div_sq hZ.hasGaussianLaw.memLp_two hε

variable {Xn Y : ℕ → Ω → ℝ} {X : Ω → ℝ}
variable
    (hY_law : ∀ n, HasLaw (Y n) (gaussianReal 0 ⟨((n + 1 : ℝ)⁻¹), by positivity⟩) P)

include hY_law

/-- A Gaussian perturbation whose variances are `(n + 1)⁻¹` converges to `0` in probability. -/
theorem tendstoInMeasure_gaussianReal_inv_succ :
    TendstoInMeasure P Y atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  -- The explicit Gaussian variance gives a deterministic upper bound tending to `0`.
  have h_bound :
      ∀ n, P {ω | ε ≤ ‖Y n ω - 0‖} ≤ ENNReal.ofReal (((n + 1 : ℝ)⁻¹) / ε ^ 2) := by
    intro n
    simp only [sub_zero]
    exact (hY_law n).measure_norm_ge_le_gaussianReal hε
  have h_rhs_real : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹) / ε ^ 2)) atTop (nhds 0) := by
    have h_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h_inv.div_const (ε ^ 2)
  have h_rhs :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n + 1 : ℝ)⁻¹) / ε ^ 2)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal h_rhs_real
  -- Squeeze the probabilities between `0` and the vanishing bound.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs ?_ h_bound
  intro n
  exact bot_le

/-- Adding centered Gaussian perturbations with variances `(n + 1)⁻¹` preserves and reflects
convergence in distribution to the same limit. -/
theorem tendstoInDistribution_iff_add_gaussianReal_inv_succ :
    TendstoInDistribution Xn atTop X (fun _ ↦ P) P ↔
      TendstoInDistribution (Xn + Y) atTop X (fun _ ↦ P) P := by
  have h_noise := tendstoInMeasure_gaussianReal_inv_succ hY_law
  constructor
  · intro hX
    simpa [Pi.add_def] using
      hX.add_of_tendstoInMeasure_const (c := 0) h_noise (fun n ↦ (hY_law n).aemeasurable)
  · intro hXY
    have h_neg : TendstoInMeasure P (-Y) atTop 0 := by
      rw [tendstoInMeasure_iff_norm] at h_noise ⊢
      intro ε hε
      simpa using h_noise ε hε
    simpa [Pi.add_def, Pi.neg_def] using
      hXY.add_of_tendstoInMeasure_const (c := 0) h_neg (fun n ↦ (hY_law n).aemeasurable.neg)

end ProbabilityTheory
