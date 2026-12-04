/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Xuanzhi Ren
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform laws on real intervals

Lebesgue measure conditioned on a nondegenerate bounded interval has a
piecewise linear cumulative distribution function. For a uniform angle on
`[0, 2π]`, the corresponding density is constant almost everywhere on that
interval. The module also gives the probability of a subinterval under the
uniform law on `[-n, n]`, with the case `n = 0` represented by a Dirac mass.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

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

/-- For a nonzero natural radius, the normalized restriction of Lebesgue measure to `[-n,n]` is a
probability measure. -/
private lemma uniformSymmetricInterval_isProbabilityMeasure {n : ℕ} (hn : n ≠ 0) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 / (2 * n : ℝ)) • volume.restrict (Set.Icc (-(n : ℝ)) n)) := by
  -- Compute the total mass of the normalized restriction measure on `[-n,n]`.
  rw [isProbabilityMeasure_iff]
  calc
    (ENNReal.ofReal (1 / (2 * n : ℝ)) • volume.restrict (Set.Icc (-(n : ℝ)) n)) Set.univ
        = ENNReal.ofReal (1 / (2 * n : ℝ)) * volume (Set.Icc (-(n : ℝ)) n) := by
            simp [Measure.smul_apply]
    _ = ENNReal.ofReal (1 / (2 * n : ℝ)) * ENNReal.ofReal ((n : ℝ) + n) := by
          simp [Real.volume_Icc]
    _ = ENNReal.ofReal ((1 / (2 * n : ℝ)) * ((n : ℝ) + n)) := by
          rw [← ENNReal.ofReal_mul]
          positivity
    _ = 1 := by
          have hnreal : (n : ℝ) ≠ 0 := by
            exact_mod_cast hn
          have hmul : (1 / (2 * n : ℝ)) * ((n : ℝ) + n) = 1 := by
            field_simp [hnreal]
            ring
          rw [hmul]
          norm_num

/-- The uniform probability law on the symmetric interval `[-n,n]`, with the degenerate case
`n = 0` realized as the Dirac law at `0`. -/
noncomputable def uniformSymmetricInterval (n : ℕ) : ProbabilityMeasure ℝ :=
  if h : n = 0 then
    diracProba 0
  else
    ⟨ENNReal.ofReal (1 / (2 * n : ℝ)) • volume.restrict (Set.Icc (-(n : ℝ)) n),
      uniformSymmetricInterval_isProbabilityMeasure h⟩

/-- The uniform probability law of radius zero is the Dirac law at zero. -/
theorem uniformSymmetricInterval_zero :
    uniformSymmetricInterval 0 = diracProba (0 : ℝ) := by
  simp [uniformSymmetricInterval]

-- Proof sketch: unfold the definition and simplify the nonzero branch.
/-- On a nondegenerate interval, the law `uniformSymmetricInterval n` has as underlying measure
the normalized restriction of Lebesgue measure to `[-n,n]`. -/
theorem uniformSymmetricInterval_toMeasure_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (uniformSymmetricInterval n : Measure ℝ) =
      ENNReal.ofReal (1 / (2 * n : ℝ)) •
        volume.restrict (Set.Icc (-(n : ℝ)) n) := by
  simp [uniformSymmetricInterval, hn]

/-- For a nonzero radius `n` and `0 ≤ R ≤ n`, the symmetric uniform law assigns mass
`ENNReal.ofReal (R / n)` to the centered interval `[-R,R]`. -/
theorem uniformSymmetricInterval_apply_Icc_of_le {n : ℕ} (hn : n ≠ 0)
    {R : ℝ} (_hRnonneg : 0 ≤ R) (hRle : R ≤ n) :
    (uniformSymmetricInterval n : Measure ℝ) (Set.Icc (-R) R) =
      ENNReal.ofReal (R / n) := by
  -- Rewrite to the normalized restriction measure on `[-n,n]`.
  rw [uniformSymmetricInterval_toMeasure_of_ne_zero hn]
  have hmeas : MeasurableSet (Set.Icc (-R) R) := isClosed_Icc.measurableSet
  have hinter :
      Set.Icc (-R) R ∩ Set.Icc (-(n : ℝ)) (n : ℝ) = Set.Icc (-R) R := by
    ext x
    constructor
    · intro hx
      exact hx.1
    · intro hx
      refine ⟨hx, ?_⟩
      constructor
      · exact le_trans (neg_le_neg hRle) hx.1
      · exact le_trans hx.2 hRle
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  -- The restriction contributes exactly the interval length `2R`.
  rw [Measure.smul_apply, Measure.restrict_apply hmeas, hinter, Real.volume_Icc]
  calc
    ENNReal.ofReal (1 / (2 * n : ℝ)) * ENNReal.ofReal (R - (-R))
        = ENNReal.ofReal ((1 / (2 * n : ℝ)) * (R - (-R))) := by
            rw [← ENNReal.ofReal_mul]
            positivity
    _ = ENNReal.ofReal (R / n) := by
      congr 1
      field_simp [hnreal]
      ring

end ProbabilityTheory
