/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

/-!
# Mellin transforms of nonnegative measures

The Mellin transform at a real exponent is the extended nonnegative integral
of the corresponding power. For the law of a nonnegative random variable it
is the extended expectation of that variable's power. At a positive exponent
the transform is positive whenever the variable is positive with positive
probability.

A finite Mellin moment controls exponents between that exponent and zero. A
finite negative moment forces the mass at zero to vanish, and for measures
with zero mass at zero, taking reciprocals reverses the exponent.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 14 and 15.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

noncomputable section

/-- The Mellin transform of a measure on `[0, ∞)`. -/
abbrev mellinTransform (μ : Measure NNReal) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (x : ℝ≥0∞) ^ s ∂μ

-- Proof sketch: unfold `mellinTransform` for the pushforward law `Measure.map X μ` and rewrite the
-- lower integral using `lintegral_map'`, so the Mellin transform becomes the extended expectation
-- of the canonical `ℝ≥0∞` power of `X`.
/-- The Mellin transform of the law of a nonnegative random variable is the lower integral of
`x ↦ x ^ s` along that variable. -/
theorem mellinTransform_map (μ : Measure Ω) (X : Ω → NNReal) (hX : AEMeasurable X μ) (s : ℝ) :
    mellinTransform (μ.map X) s =
      ∫⁻ ω, (X ω : ℝ≥0∞) ^ s ∂μ := by
  have hpow : AEMeasurable (fun x : NNReal ↦ (x : ℝ≥0∞) ^ s) (μ.map X) :=
    (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).measurable.aemeasurable
  simpa [mellinTransform] using
    (lintegral_map' hpow hX)

/-- If a measurable nonnegative function is positive on an event of positive probability, then its
pushforward law has strictly positive Mellin transform at every positive order. -/
theorem mellinTransform_map_pos {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → NNReal}
    (hV : Measurable V) {t : ℝ} (ht : 0 < t) (hV_pos : 0 < μ (V ⁻¹' Set.Ioi 0)) :
    0 < mellinTransform (μ.map V) t := by
  have hkernel : Measurable (fun x : NNReal ↦ (x : ℝ≥0∞) ^ t) :=
    (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).measurable
  have hpow : Measurable (fun ω ↦ (V ω : ℝ≥0∞) ^ t) := hkernel.comp hV
  rw [mellinTransform_map μ V hV.aemeasurable t, lintegral_pos_iff_support hpow]
  refine hV_pos.trans_le (measure_mono ?_)
  intro ω hω
  have hω_pos : 0 < (V ω : ℝ≥0∞) := ENNReal.coe_pos.mpr (Set.mem_Ioi.mp hω)
  exact (ENNReal.rpow_pos_of_nonneg hω_pos ht.le).ne'

/-- The positive Mellin kernel at a smaller exponent is bounded by
`1 + x ^ ε₀`. -/
private lemma ennreal_rpow_le_one_add_rpow (x : NNReal) {s ε₀ : ℝ} (hs : 0 ≤ s) (hs_le : s ≤ ε₀) :
    ((x : ℝ≥0∞) ^ s) ≤ 1 + ((x : ℝ≥0∞) ^ ε₀) := by
  -- Split into the regimes `x ≤ 1` and `1 ≤ x`, where exponent monotonicity goes in opposite
  -- directions.
  by_cases hx : (x : ℝ≥0∞) ≤ 1
  · calc
      ((x : ℝ≥0∞) ^ s) ≤ (x : ℝ≥0∞) ^ (0 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_ge hx hs
      _ = 1 := by simp
      _ ≤ 1 + ((x : ℝ≥0∞) ^ ε₀) := by simp
  · have hx' : (1 : ℝ≥0∞) ≤ (x : ℝ≥0∞) := le_of_not_ge hx
    calc
      ((x : ℝ≥0∞) ^ s) ≤ (x : ℝ≥0∞) ^ ε₀ :=
        ENNReal.rpow_le_rpow_of_exponent_le hx' hs_le
      _ ≤ 1 + ((x : ℝ≥0∞) ^ ε₀) := by simp

/-- The negative Mellin kernel at a smaller exponent is bounded by
`1 + x ^ (-ε₀)`. -/
private lemma ennreal_rpow_neg_le_one_add_rpow_neg (x : NNReal) {s ε₀ : ℝ}
    (hs : 0 ≤ s) (hs_le : s ≤ ε₀) :
    ((x : ℝ≥0∞) ^ (-s)) ≤ 1 + ((x : ℝ≥0∞) ^ (-ε₀)) := by
  -- The same two-region split works after reversing exponent monotonicity on `[0,1]`.
  by_cases hx : (x : ℝ≥0∞) ≤ 1
  · calc
      ((x : ℝ≥0∞) ^ (-s)) ≤ (x : ℝ≥0∞) ^ (-ε₀) := by
        refine ENNReal.rpow_le_rpow_of_exponent_ge hx ?_
        linarith
      _ ≤ 1 + ((x : ℝ≥0∞) ^ (-ε₀)) := by simp
  · have hx' : (1 : ℝ≥0∞) ≤ (x : ℝ≥0∞) := le_of_not_ge hx
    calc
      ((x : ℝ≥0∞) ^ (-s)) ≤ (x : ℝ≥0∞) ^ (0 : ℝ) := by
        refine ENNReal.rpow_le_rpow_of_exponent_le hx' ?_
        linarith
      _ = 1 := by simp
      _ ≤ 1 + ((x : ℝ≥0∞) ^ (-ε₀)) := by simp

/-- A finite positive Mellin moment controls all smaller
nonnegative exponents. -/
lemma mellinTransform_lt_top_of_le_exponent (μ : Measure NNReal) [IsProbabilityMeasure μ]
    {s ε₀ : ℝ} (hs : 0 ≤ s) (hs_le : s ≤ ε₀) (hμ_moment : mellinTransform μ ε₀ < ∞) :
    mellinTransform μ s < ∞ := by
  -- Compare the kernel pointwise with an integrable envelope and integrate the inequality.
  calc
    mellinTransform μ s
      = ∫⁻ x, (x : ℝ≥0∞) ^ s ∂μ := rfl
    _ ≤ ∫⁻ x, (1 + (x : ℝ≥0∞) ^ ε₀) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      exact ennreal_rpow_le_one_add_rpow x hs hs_le
    _ < ∞ := by
      rw [lintegral_add_right]
      · have hone : (∫⁻ x, (1 : ℝ≥0∞) ∂μ) < ∞ := by
          simp
        simpa [mellinTransform] using ENNReal.add_lt_top.2 ⟨hone, hμ_moment⟩
      · exact (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).measurable

/-- A finite negative Mellin moment controls all smaller
nonnegative exponents. -/
lemma mellinTransform_neg_lt_top_of_le_exponent (μ : Measure NNReal) [IsProbabilityMeasure μ]
    {s ε₀ : ℝ} (hs : 0 ≤ s) (hs_le : s ≤ ε₀) (hμ_moment : mellinTransform μ (-ε₀) < ∞) :
    mellinTransform μ (-s) < ∞ := by
  -- The negative kernels admit the same `1 + x ^ (-ε₀)` envelope.
  calc
    mellinTransform μ (-s)
      = ∫⁻ x, (x : ℝ≥0∞) ^ (-s) ∂μ := rfl
    _ ≤ ∫⁻ x, (1 + (x : ℝ≥0∞) ^ (-ε₀)) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      exact ennreal_rpow_neg_le_one_add_rpow_neg x hs hs_le
    _ < ∞ := by
      rw [lintegral_add_right]
      · have hone : (∫⁻ x, (1 : ℝ≥0∞) ∂μ) < ∞ := by
          simp
        simpa [mellinTransform] using ENNReal.add_lt_top.2 ⟨hone, hμ_moment⟩
      · exact (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).measurable

/-- Finiteness of a negative Mellin moment forces zero mass at `0`. -/
lemma measure_zero_of_mellinTransform_neg_lt_top (μ : Measure NNReal) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (hμ_moment : mellinTransform μ (-s) < ∞) :
    μ {0} = 0 := by
  -- A positive atom at `0` would contribute `∞` to the negative Mellin integral.
  by_contra hμ_zero
  have hsingleton :
      (∫⁻ x in ({0} : Set NNReal), (x : ℝ≥0∞) ^ (-s) ∂μ) = ∞ := by
    have hconst :
        (fun x : NNReal ↦ (x : ℝ≥0∞) ^ (-s)) =ᵐ[μ.restrict ({0} : Set NNReal)] fun _ ↦ ∞ := by
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : NNReal))] with x hx
      have hx0 : x = 0 := by
        simpa using hx
      simpa only [hx0, ENNReal.coe_zero] using ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)
    rw [lintegral_congr_ae hconst, lintegral_const]
    simp [hμ_zero]
  have htop : mellinTransform μ (-s) = ∞ := by
    apply top_unique
    calc
      ∞ = ∫⁻ x in ({0} : Set NNReal), (x : ℝ≥0∞) ^ (-s) ∂μ := hsingleton.symm
      _ ≤ ∫⁻ x, (x : ℝ≥0∞) ^ (-s) ∂μ := by
        simpa using
          (lintegral_mono_set (μ := μ) (f := fun x : NNReal ↦ (x : ℝ≥0∞) ^ (-s))
            (Set.singleton_subset_iff.mpr (by simp : (0 : NNReal) ∈ Set.univ)))
  exact (ne_of_lt hμ_moment) htop

/-- Mellin transforms of inversion pushforwards are the negative
Mellin transforms, once the law has no atom at `0`. -/
lemma mellinTransform_map_inv_eq_neg (μ : Measure NNReal) (hμ0 : μ {0} = 0) {s : ℝ} :
    mellinTransform (μ.map fun x : NNReal ↦ x⁻¹) s = mellinTransform μ (-s) := by
  -- Rewrite the pushforward integral and compare the kernels away from the null atom at `0`.
  rw [mellinTransform_map (μ := μ) (X := fun x : NNReal ↦ x⁻¹)]
  · refine lintegral_congr_ae ?_
    have hμ_ae : ∀ᵐ x ∂μ, x ≠ 0 := by
      simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using hμ0
    filter_upwards [hμ_ae] with x hx
    rw [ENNReal.coe_inv hx, ENNReal.inv_rpow, ENNReal.rpow_neg]
  · exact measurable_id.inv.aemeasurable

end

end ProbabilityTheory
