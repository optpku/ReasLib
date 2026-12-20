/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import ReasLib.Probability.Moments.Determinacy

/-!
# Moment determinacy of real Gaussian laws

A Gaussian law on `ℝ` has finite exponential moments of the absolute value at
every real rate. It is therefore determined by its raw moments among probability
laws with all absolute moments finite. Its characteristic function is real
analytic everywhere, and its complex moment-generating function is entire.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- A Gaussian law has finite exponential moments of `|x|` at every
real rate. -/
lemma integrable_exp_abs_mul_abs_gaussianReal (μ : ℝ) (σ2 : NNReal) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (|t| * |x|)) (gaussianReal μ σ2) := by
  -- Proof comment: combine the explicit Gaussian exponential moments at `t` and `-t`, then
  -- convert the two one-sided bounds into the absolute-value exponential bound.
  exact ProbabilityTheory.integrable_exp_abs_mul_abs
    (μ := gaussianReal μ σ2) (X := id) (t := t)
    (by simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := σ2) t)
    (by simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := σ2) (-t))

/-- A Gaussian law on `ℝ` is moment determinate. -/
theorem isMomentDeterminate_gaussianReal (μ : ℝ) (σ2 : NNReal) :
    Measure.IsMomentDeterminate (gaussianReal μ σ2) := by
  exact
    (method_of_moments_of_integrable_exp_abs (gaussianReal μ σ2) zero_lt_one
      (by simpa only [abs_one] using integrable_exp_abs_mul_abs_gaussianReal μ σ2 1)).2

/-- A probability law with finite absolute moments of every order equals the Gaussian law
if all its raw moments agree with those of that Gaussian. -/
theorem eq_gaussianReal_of_forall_moment_eq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (μ : ℝ) (σ2 : NNReal)
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_mom : ∀ n : ℕ, moment id n ν = moment id n (gaussianReal μ σ2)) :
    ν = gaussianReal μ σ2 := by
  symm
  exact Measure.IsMomentDeterminate.eq_of_forall_moment_eq
    (μ := gaussianReal μ σ2) (ν := ν) (isMomentDeterminate_gaussianReal μ σ2) hν_moments
    (fun n ↦ (h_mom n).symm)

/-- The characteristic function of a Gaussian law is
analytic on `ℝ`. -/
theorem analyticOn_charFun_gaussianReal (μ : ℝ) (σ2 : NNReal) :
    AnalyticOn ℝ (charFun (gaussianReal μ σ2)) Set.univ := by
  exact
    (method_of_moments_of_integrable_exp_abs (gaussianReal μ σ2) zero_lt_one
      (by simpa only [abs_one] using integrable_exp_abs_mul_abs_gaussianReal μ σ2 1)).1

/-- The complex moment-generating function of a Gaussian law is entire because its
exponential integrability set is the whole real line. -/
theorem analyticOn_complexMGF_id_gaussianReal (μ : ℝ) (σ2 : NNReal) :
    AnalyticOn ℂ (complexMGF id (gaussianReal μ σ2)) Set.univ := by
  simpa [integrableExpSet_id_gaussianReal] using
    (analyticOn_complexMGF (X := id) (μ := gaussianReal μ σ2))

end ProbabilityTheory
