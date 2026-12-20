/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Dirichlet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Lebesgue integral of the rational indicator

The rational points of the real line form a countable Lebesgue
null set. Their indicator is therefore zero almost everywhere
for every restriction of Lebesgue measure, and it has integral
zero on every set. In particular, the Dirichlet function is
Lebesgue integrable on the closed unit interval with integral zero.
-/

public section

namespace MeasureTheory

/-- The set of real numbers represented by rationals has zero Lebesgue measure. -/
theorem realRationals_measure_zero :
    volume realRationals = 0 := by
  exact Set.Countable.measure_zero (Set.countable_range (fun q : ℚ => (q : ℝ))) volume

/-- The indicator of the rational reals is almost everywhere zero for every restricted Lebesgue measure. -/
theorem realRationals_indicator_ae_eq_zero (s : Set ℝ) :
    realRationals.indicator (fun _ : ℝ => (1 : ℝ)) =ᵐ[volume.restrict s]
      (fun _ : ℝ => (0 : ℝ)) := by
  have hmeasurable : MeasurableSet realRationals := by
    exact Set.Countable.measurableSet (Set.countable_range (fun q : ℚ => (q : ℝ)))
  have hrestrict_zero : (volume.restrict s) realRationals = 0 := by
    rw [Measure.restrict_apply hmeasurable]
    exact measure_mono_null (Set.inter_subset_left) realRationals_measure_zero
  have hae_empty : realRationals =ᵐ[volume.restrict s] (∅ : Set ℝ) :=
    ae_eq_empty.2 hrestrict_zero
  have hindicator :
      realRationals.indicator (fun _ : ℝ => (1 : ℝ)) =ᵐ[volume.restrict s]
        (∅ : Set ℝ).indicator (fun _ : ℝ => (1 : ℝ)) := by
    exact indicator_ae_eq_of_ae_eq_set hae_empty
  simpa using hindicator

/-- The rational-real indicator is integrable on every set under Lebesgue measure. -/
theorem integrableOn_realRationals_indicator (s : Set ℝ) :
    IntegrableOn (realRationals.indicator (fun _ : ℝ => (1 : ℝ))) s volume := by
  have hae := realRationals_indicator_ae_eq_zero s
  have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) s volume := by
    simpa using integrableOn_zero
  exact (integrableOn_congr_fun_ae (s := s) (μ := volume)
    (f := realRationals.indicator (fun _ : ℝ => (1 : ℝ)))
    (g := fun _ : ℝ => (0 : ℝ)) hae).2 hzero

/-- The restricted Lebesgue integral of the rational-real indicator is zero on every set. -/
theorem integral_realRationals_indicator_eq_zero (s : Set ℝ) :
    (∫ x in s, realRationals.indicator (fun _ : ℝ => (1 : ℝ)) x ∂ volume) = 0 := by
  have hae := realRationals_indicator_ae_eq_zero s
  calc
    (∫ x in s, realRationals.indicator (fun _ : ℝ => (1 : ℝ)) x ∂ volume) =
        ∫ x in s, (0 : ℝ) ∂ volume := integral_congr_ae hae
    _ = 0 := by simp

/-- The Dirichlet function is Lebesgue integrable on the closed unit interval, with integral
zero, since the set of rational real numbers has measure zero. -/
theorem integrableOn_dirichlet_unitInterval_and_integral_eq_zero :
    IntegrableOn Real.dirichlet (Set.Icc 0 1) volume ∧
      (∫ x in Set.Icc 0 1, Real.dirichlet x ∂volume) = 0 := by
  rw [Real.dirichlet_eq_indicator]
  exact ⟨integrableOn_realRationals_indicator _, integral_realRationals_indicator_eq_zero _⟩

end MeasureTheory
