/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A logarithmic singularity at zero

The function `x ↦ log |x| / x` is nonintegrable on every nondegenerate
closed interval containing zero, including when zero is an endpoint.
Near zero its absolute value dominates `1 / |x|`, whose singularity
prevents integrability.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 5, Section 5.3.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

/-- The quotient of the logarithm of the absolute value by the identity is not
integrable on any nondegenerate closed real interval containing zero. -/
theorem MeasureTheory.not_integrableOn_log_abs_div_id_Icc
    {a b : ℝ} (hab : a < b) (hzero : 0 ∈ Set.Icc a b) :
    ¬ MeasureTheory.IntegrableOn (fun x : ℝ => Real.log (|x|) / x) (Set.Icc a b) := by
  have hlog_tendsto :
      Filter.Tendsto (fun x => ‖Real.log (|x|)‖) (𝓝[≠] (0 : ℝ)) Filter.atTop := by
    simpa [Real.log_abs, Real.norm_eq_abs] using!
      (Filter.tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero))
  have hlog_eventually :
      ∀ᶠ x in 𝓝[≠] (0 : ℝ), (1 : ℝ) ≤ ‖Real.log (|x|)‖ :=
    hlog_tendsto.eventually_ge_atTop 1
  have hbigO :
      (fun x : ℝ => x⁻¹) =O[𝓝[≠] (0 : ℝ)] (fun x => Real.log (|x|) / x) := by
    refine Asymptotics.IsBigO.of_bound (1 : ℝ) ?_
    filter_upwards [hlog_eventually] with x hx
    have hx' : (1 : ℝ) ≤ |Real.log (|x|)| := by
      simpa [Real.norm_eq_abs] using hx
    have hdiv : (1 : ℝ) / |x| ≤ |Real.log (|x|)| / |x| :=
      div_le_div_of_nonneg_right hx' (abs_nonneg x)
    have hineq : ‖x⁻¹‖ ≤ ‖Real.log (|x|) / x‖ := by
      simpa [Real.norm_eq_abs, abs_div, abs_inv, one_div] using hdiv
    simpa using hineq
  have hnot_interval :
      ¬ IntervalIntegrable (fun x : ℝ => Real.log (|x|) / x) volume a b := by
    refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := (0 : ℝ)) ?_ (ne_of_lt hab) ?_
    · simpa using hbigO
    · exact Set.mem_uIcc_of_le hzero.1 hzero.2
  intro h_integrable
  have hinterval :
      IntervalIntegrable (fun x : ℝ => Real.log (|x|) / x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume)
      (f := fun x : ℝ => Real.log (|x|) / x) hab.le).2 h_integrable
  exact hnot_interval hinterval
