module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw

public section

open MeasureTheory

namespace ProbabilityTheory

universe u

/-- The CDF of Lebesgue measure conditioned on a nondegenerate closed interval `[a, b]`
is zero below `a`, linear with value `(x - a) / (b - a)` on `[a, b)`,
and one at and above `b`. -/
theorem cdf_cond_volume_Icc {a b : ℝ} (h : a < b) (x : ℝ) :
    cdf (cond volume (Set.Icc a b)) x =
      if x < a then 0 else if x < b then (x - a) / (b - a) else 1 := by
  have hIcc_ne_zero : volume (Set.Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h)
  have hIcc_ne_top : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (cond volume (Set.Icc a b)) :=
    cond_isProbabilityMeasure_of_finite hIcc_ne_zero hIcc_ne_top
  rw [@cdf_eq_real (cond volume (Set.Icc a b)) hprob x, measureReal_def,
    cond_apply measurableSet_Icc]
  by_cases hxa : x < a
  · have hinter : Set.Icc a b ∩ Set.Iic x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (not_le.mpr hxa) (hy.1.1.trans hy.2)
    simp [hxa, hinter]
  · by_cases hxb : x < b
    · have hinter : Set.Icc a b ∩ Set.Iic x = Set.Icc a x := by
        ext y
        exact ⟨fun hy ↦ ⟨hy.1.1, hy.2⟩, fun hy ↦ ⟨⟨hy.1, hy.2.trans hxb.le⟩, hy.2⟩⟩
      rw [if_neg hxa, if_pos hxb, hinter, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (sub_nonneg.mpr h.le),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_not_gt hxa))]
      rw [div_eq_mul_inv, mul_comm]
    · have hinter : Set.Icc a b ∩ Set.Iic x = Set.Icc a b := by
        ext y
        exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, hy.2.trans (le_of_not_gt hxb)⟩⟩
      rw [if_neg hxa, if_neg hxb, hinter, ENNReal.inv_mul_cancel hIcc_ne_zero hIcc_ne_top,
        ENNReal.toReal_one]

/-- A real-valued angle uniformly distributed on `[0, 2π]` has law given by Lebesgue measure
conditioned on that interval. -/
theorem hasLaw_uniform_angle
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : pdf.IsUniform X (Set.Icc 0 (2 * Real.pi)) P) :
    HasLaw X (cond volume (Set.Icc 0 (2 * Real.pi))) P := by
  refine ⟨?_, hX⟩
  have hIcc_ne_zero : volume (Set.Icc 0 (2 * Real.pi)) ≠ 0 := by
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hIcc_ne_top : volume (Set.Icc 0 (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact pdf.IsUniform.aemeasurable hIcc_ne_zero hIcc_ne_top hX

/-- For an angle uniformly distributed on `[0, 2π]`, the CDF of its pushforward law is zero
below zero, `x / (2 * Real.pi)` for `0 ≤ x < 2 * Real.pi`, and one at and above `2π`. -/
theorem cdf_uniform_angle
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : pdf.IsUniform X (Set.Icc 0 (2 * Real.pi)) P) (x : ℝ) :
    cdf (Measure.map X P) x =
      if x < 0 then 0 else if x < 2 * Real.pi then x / (2 * Real.pi) else 1 := by
  rw [show Measure.map X P = cond volume (Set.Icc 0 (2 * Real.pi)) from hX]
  have h : 0 < 2 * Real.pi := by positivity
  simpa only [sub_zero] using cdf_cond_volume_Icc h x

/-- For an angle uniformly distributed on `[0, 2π]`, the real-valued density is
`(2 * Real.pi)⁻¹` on `(0, 2π)` and zero elsewhere, Lebesgue-almost everywhere. -/
theorem pdf_toReal_ae_eq_uniform_angle
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : pdf.IsUniform X (Set.Icc 0 (2 * Real.pi)) P) :
    (fun x : ℝ ↦ (pdf X P volume x).toReal) =ᵐ[volume]
      fun x ↦ if 0 < x ∧ x < 2 * Real.pi then (2 * Real.pi)⁻¹ else 0 := by
  have htwo_pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have hconst : ((volume (Set.Icc 0 (2 * Real.pi)))⁻¹).toReal = (2 * Real.pi)⁻¹ := by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_inv, ENNReal.toReal_ofReal htwo_pi_nonneg]
  filter_upwards
    [pdf.IsUniform.pdf_toReal_ae_eq measurableSet_Icc hX,
      (Ioo_ae_eq_Icc : Set.Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume] Set.Icc 0 (2 * Real.pi)).symm]
    with x hxpdf hxset
  rw [hxpdf]
  by_cases hmem : x ∈ Set.Ioo 0 (2 * Real.pi)
  · have hmem' : x ∈ Set.Icc 0 (2 * Real.pi) := Eq.mpr hxset hmem
    have hx : 0 < x ∧ x < 2 * Real.pi := hmem
    rw [Set.indicator_of_mem hmem', if_pos hx]
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using hconst
  · have hmem' : x ∉ Set.Icc 0 (2 * Real.pi) := fun hxIcc ↦ hmem (Eq.mp hxset hxIcc)
    have hx : ¬ (0 < x ∧ x < 2 * Real.pi) := hmem
    rw [Set.indicator_of_notMem hmem', if_neg hx, ENNReal.toReal_zero]

end ProbabilityTheory
