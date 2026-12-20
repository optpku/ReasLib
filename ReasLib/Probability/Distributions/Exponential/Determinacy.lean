/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Exponential.MGF
public import ReasLib.Probability.Moments.Determinacy

import Mathlib.Tactic.Linarith

/-!
# Moment determinacy of the exponential law

A positive-rate exponential law has a finite absolute exponential moment at
half its rate. Consequently, its characteristic function is real analytic
on the real line, and any probability law with all absolute moments finite
and the same raw moments equals this exponential law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- At half its positive rate, an exponential law has an integrable exponential moment of the
absolute value. -/
private theorem expMeasure_integrableExpAbs_halfRate (θ : ℝ) (hθ : 0 < θ) :
    Integrable (fun x : ℝ ↦ Real.exp ((θ / 2) * |x|)) (expMeasure θ) := by
  have ht : θ / 2 < θ := by linarith
  have hmgf : 0 < mgf id (expMeasure θ) (θ / 2) := by
    rw [mgf_id_expMeasure θ hθ ht]
    exact div_pos hθ (sub_pos.mpr ht)
  have hInt : Integrable (fun x : ℝ ↦ Real.exp ((θ / 2) * x)) (expMeasure θ) := by
    by_contra hNot
    exact hmgf.ne' (mgf_undef (X := id) hNot)
  have hSupport : ∀ᵐ x ∂expMeasure θ, 0 ≤ x :=
    (HasLaw.id (μ := expMeasure θ)).ae_nonneg_of_expMeasure
  refine hInt.congr ?_
  filter_upwards [hSupport] with x hx
  rw [abs_of_nonneg hx]

/-- The exponential law with rate `θ > 0` is
moment determinate. -/
theorem isMomentDeterminate_expMeasure (θ : ℝ) (hθ : 0 < θ) :
    Measure.IsMomentDeterminate (expMeasure θ) := by
  exact
    (@method_of_moments_of_integrable_exp_abs (expMeasure θ) (isProbabilityMeasure_expMeasure hθ)
      (θ / 2) (by linarith) (expMeasure_integrableExpAbs_halfRate θ hθ)).2

/-- A probability law with finite absolute moments of every order equals the exponential law
of positive rate `θ` if their raw moments agree. -/
theorem eq_expMeasure_of_forall_moment_eq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (θ : ℝ) (hθ : 0 < θ)
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_mom : ∀ n : ℕ, moment id n ν = moment id n (expMeasure θ)) :
    ν = expMeasure θ := by
  symm
  exact Measure.IsMomentDeterminate.eq_of_forall_moment_eq
    (μ := expMeasure θ) (ν := ν) (isMomentDeterminate_expMeasure θ hθ) hν_moments
    (fun n ↦ (h_mom n).symm)

/-- The characteristic function of the
exponential law with rate `θ > 0` is analytic on `ℝ`. -/
theorem analyticOn_charFun_expMeasure (θ : ℝ) (hθ : 0 < θ) :
    AnalyticOn ℝ (charFun (expMeasure θ)) Set.univ := by
  exact
    (@method_of_moments_of_integrable_exp_abs (expMeasure θ) (isProbabilityMeasure_expMeasure hθ)
      (θ / 2) (by linarith) (expMeasure_integrableExpAbs_halfRate θ hθ)).1

end ProbabilityTheory
