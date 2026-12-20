/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Layercake
public import ReasLib.MeasureTheory.Integral.Countable

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Layer-cake bounds by sums of tail measures

For an almost-everywhere nonnegative measurable real function, its
lower integral lies between two sums of tail measures. The lower
bound sums closed superlevel sets at positive integer thresholds.
The upper bound sums strict superlevel sets at nonnegative integer
thresholds. These estimates come from bounding the layer-cake
integral on each unit interval.

On a probability space, failure of integrability forces the sum of
the strict tail probabilities at positive integers to be infinite.
-/

public section

open scoped BigOperators ENNReal Function

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On each unit interval `(n, n + 1]`, the tail function
`t ↦ μ {ω | t ≤ f ω}` is bounded below by the constant value `μ {ω | n + 1 ≤ f ω}`. -/
lemma measure_superlevel_le_lintegral_tail_on_unit_interval {f : Ω → ℝ} (n : ℕ) :
    μ {ω | (n + 1 : ℝ) ≤ f ω} ≤
      ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), μ {ω | t ≤ f ω} ∂volume := by
  have hpoint :
      ∀ᵐ t ∂volume.restrict (Set.Ioc (n : ℝ) (n + 1)),
        μ {ω | (n + 1 : ℝ) ≤ f ω} ≤ μ {ω | t ≤ f ω} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsubset : {ω | (n + 1 : ℝ) ≤ f ω} ⊆ {ω | t ≤ f ω} := by
      intro ω hω
      exact le_trans ht.2 hω
    exact measure_mono hsubset
  -- Compare the interval integral with the constant lower bound coming from the right endpoint.
  calc
    μ {ω | (n + 1 : ℝ) ≤ f ω}
        = ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), μ {ω | (n + 1 : ℝ) ≤ f ω} ∂volume := by
            rw [MeasureTheory.setLIntegral_const]
            simp [Real.volume_Ioc]
    _ ≤ ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), μ {ω | t ≤ f ω} ∂volume := by
          exact MeasureTheory.lintegral_mono_ae hpoint

/-- On each unit interval `(n, n + 1]`, the tail function
`t ↦ μ {ω | t < f ω}` is bounded above by the constant value `μ {ω | n < f ω}`. -/
lemma lintegral_tail_on_unit_interval_le_measure_strict_superlevel {f : Ω → ℝ} (n : ℕ) :
    ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), μ {ω | t < f ω} ∂volume ≤
      μ {ω | (n : ℝ) < f ω} := by
  have hpoint :
      ∀ᵐ t ∂volume.restrict (Set.Ioc (n : ℝ) (n + 1)),
        μ {ω | t < f ω} ≤ μ {ω | (n : ℝ) < f ω} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsubset : {ω | t < f ω} ⊆ {ω | (n : ℝ) < f ω} := by
      intro ω hω
      exact lt_trans ht.1 hω
    exact measure_mono hsubset
  -- Compare pointwise on the interval and then evaluate the constant interval integral.
  calc
    ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), μ {ω | t < f ω} ∂volume
        ≤ ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), μ {ω | (n : ℝ) < f ω} ∂volume := by
            exact MeasureTheory.lintegral_mono_ae hpoint
    _ = μ {ω | (n : ℝ) < f ω} := by
          rw [MeasureTheory.setLIntegral_const]
          simp [Real.volume_Ioc]

/-- For a measurable real-valued function that is
nonnegative almost everywhere, the sum of the measures of the superlevel sets `{f ≥ n}` over
positive integers is bounded above by the nonnegative integral of `f`. -/
theorem tsum_measure_superlevel_nat_le_lintegral {f : Ω → ℝ} (hf : Measurable f)
    (h_nonneg : 0 ≤ᵐ[μ] f) :
    (∑' n : ℕ, μ {ω | (n + 1 : ℝ) ≤ f ω}) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := by
  -- Rewrite the integral as the tail integral over `(0, ∞)` and decompose into unit intervals.
  rw [MeasureTheory.lintegral_eq_lintegral_meas_le μ h_nonneg hf.aemeasurable,
    lintegral_Ioi_eq_tsum_lintegral_Ioc_nat]
  -- Each summand is controlled by the tail measure at the right endpoint of the interval.
  exact ENNReal.tsum_le_tsum fun n =>
    measure_superlevel_le_lintegral_tail_on_unit_interval (μ := μ) (f := f) n

/-- For a measurable real-valued function that is
nonnegative almost everywhere, the nonnegative integral of `f` is bounded above by the sum of the
measures of the strict superlevel sets `{f > n}` over natural numbers. -/
theorem lintegral_le_tsum_measure_strict_superlevel_nat {f : Ω → ℝ} (hf : Measurable f)
    (h_nonneg : 0 ≤ᵐ[μ] f) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ∑' n : ℕ, μ {ω | ((n : ℝ) < f ω)} := by
  -- Rewrite the integral using the strict tail version of layer cake and split into unit intervals.
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt μ h_nonneg hf.aemeasurable,
    lintegral_Ioi_eq_tsum_lintegral_Ioc_nat]
  -- Each unit-interval contribution is bounded by the strict superlevel set at the left endpoint.
  exact ENNReal.tsum_le_tsum fun n =>
    lintegral_tail_on_unit_interval_le_measure_strict_superlevel (μ := μ) (f := f) n

/-- For a measurable, almost-everywhere nonnegative real random variable on a probability
space, nonintegrability forces the sum of the strict tail probabilities at positive integer
thresholds to be infinite. -/
lemma tsum_measure_strict_superlevel_succ_eq_top_of_not_integrable
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nonneg : 0 ≤ᵐ[μ] Z) (hZ_not_int : ¬ Integrable Z μ) :
    (∑' n : ℕ, μ {ω | Z ω ∈ Set.Ioi (((n + 1 : ℕ) : ℝ))}) = ⊤ := by
  by_contra htail
  have hzero_ne_top : μ {ω | Z ω ∈ Set.Ioi (((0 : ℕ) : ℝ))} ≠ ⊤ := by simp
  have hfull_ne_top : (∑' n : ℕ, μ {ω | Z ω ∈ Set.Ioi (n : ℝ)}) ≠ ⊤ := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact ENNReal.add_ne_top.2 ⟨hzero_ne_top, htail⟩
  have hlintegral_lt_top :
      ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hfull_ne_top)
    simpa [Set.mem_Ioi] using
      (lintegral_le_tsum_measure_strict_superlevel_nat (μ := μ) hZ_meas hZ_nonneg)
  have hZ_int : Integrable Z μ := by
    -- Proof comment: finite `lintegral` is the missing integrability component for an
    -- a.e.-nonnegative real random variable.
    refine ⟨hZ_meas.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hZ_nonneg]
    exact hlintegral_lt_top
  exact hZ_not_int hZ_int

end MeasureTheory
