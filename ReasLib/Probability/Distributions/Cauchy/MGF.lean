/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Cauchy
public import ReasLib.Probability.Moments.MGF

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential moments of the Cauchy law

A nondegenerate Cauchy law has an integrable exponential tilt only at
zero. For either sign of a nonzero tilt, exponential growth in one tail
outweighs the quadratic decay of the density. The extended logarithmic
moment-generating function is consequently zero at zero and infinite
elsewhere.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open Filter MeasureTheory Set
open scoped ProbabilityTheory

namespace ProbabilityTheory

/-- On a sufficiently far right tail, a positive exponential divided
by `x²` dominates `x⁻¹`. -/
private lemma eventually_inv_le_const_mul_exp_div_sq {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ≥ R, x⁻¹ ≤ C * Real.exp (a * x) / x ^ (2 : ℕ) := by
  rcases
      eventually_atTop.1
        ((tendsto_exp_mul_div_rpow_atTop 1 a ha).eventually_ge_atTop (1 / C)) with
    ⟨R, hR⟩
  refine ⟨max R 1, le_max_right _ _, ?_⟩
  intro x hx
  have hxR : R ≤ x := le_trans (le_max_left _ _) hx
  have hx_one : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_one
  have htail : 1 / C ≤ Real.exp (a * x) / x := by
    simpa only [Real.rpow_one] using hR x hxR
  have hmul_div : (1 / C) * x ≤ Real.exp (a * x) := by
    exact (le_div_iff₀ hx_pos).1 htail
  have hx_le : x ≤ C * Real.exp (a * x) := by
    have hmul := mul_le_mul_of_nonneg_left hmul_div hC.le
    calc
      x = C * ((1 / C) * x) := by field_simp [hC.ne']
      _ ≤ C * Real.exp (a * x) := hmul
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  refine (le_div_iff₀ hx_sq_pos).2 ?_
  calc
    x⁻¹ * x ^ 2 = x := by field_simp [hx_ne]
    _ ≤ C * Real.exp (a * x) := hx_le

/-- Membership in `integrableExpSet` for a nondegenerate Cauchy law
rewrites to Lebesgue integrability against the explicit real Cauchy density. -/
private lemma integrable_mul_cauchyPDFReal_of_mem_integrableExpSet
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) {t : ℝ}
    (ht_mem : t ∈ integrableExpSet id (cauchyMeasure x₀ γ)) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x) * cauchyPDFReal x₀ γ x) volume := by
  change Integrable (fun x : ℝ ↦ Real.exp (t * x)) (cauchyMeasure x₀ γ) at ht_mem
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ] at ht_mem
  have hfinite : ∀ᵐ x ∂volume, cauchyPDF x₀ γ x < ⊤ := by
    exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hraw :
      Integrable
        (fun x : ℝ ↦ Real.exp (t * x) * (cauchyPDF x₀ γ x).toReal) volume :=
    (MeasureTheory.integrable_withDensity_iff
      (μ := volume) (f := cauchyPDF x₀ γ) (hf := measurable_cauchyPDF x₀ γ)
      (hflt := hfinite)).1 ht_mem
  have hpdf_toReal :
      (fun x : ℝ ↦ Real.exp (t * x) * (cauchyPDF x₀ γ x).toReal) =
        fun x : ℝ ↦ Real.exp (t * x) * cauchyPDFReal x₀ γ x := by
    funext x
    rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos x₀ hγ x).le]
  exact hpdf_toReal ▸ hraw

/-- Lebesgue integrability against the explicit real Cauchy density
puts the corresponding tilt back into `integrableExpSet`. -/
private lemma mem_integrableExpSet_of_integrable_mul_cauchyPDFReal
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) {t : ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (t * x) * cauchyPDFReal x₀ γ x) volume) :
    t ∈ integrableExpSet id (cauchyMeasure x₀ γ) := by
  change Integrable (fun x : ℝ ↦ Real.exp (t * x)) (cauchyMeasure x₀ γ)
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
  have hfinite : ∀ᵐ x ∂volume, cauchyPDF x₀ γ x < ⊤ := by
    exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hpdf_toReal :
      (fun x : ℝ ↦ Real.exp (t * x) * (cauchyPDF x₀ γ x).toReal) =
        fun x : ℝ ↦ Real.exp (t * x) * cauchyPDFReal x₀ γ x := by
    funext x
    rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos x₀ hγ x).le]
  have hraw :
      Integrable
        (fun x : ℝ ↦ Real.exp (t * x) * (cauchyPDF x₀ γ x).toReal) volume := by
    exact hpdf_toReal.symm ▸ hInt
  exact
    (MeasureTheory.integrable_withDensity_iff
      (μ := volume) (f := cauchyPDF x₀ γ) (hf := measurable_cauchyPDF x₀ γ)
      (hflt := hfinite)).2 hraw

/-- On a sufficiently far right tail, the positive tilted Cauchy
density dominates `|x⁻¹|`. -/
private lemma eventually_norm_inv_le_norm_exp_mul_cauchyPDFReal_right_tail
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∃ R : ℝ, ∀ x ≥ R, ‖x⁻¹‖ ≤ ‖Real.exp (t * x) * cauchyPDFReal x₀ γ x‖ := by
  have hgamma_pos : 0 < (γ : ℝ) := by
    exact_mod_cast (show 0 < γ from pos_iff_ne_zero.mpr hγ)
  have hconst_pos : 0 < (γ : ℝ) / (5 * Real.pi) := by
    have hpi_pos : 0 < 5 * Real.pi := by positivity
    exact div_pos hgamma_pos hpi_pos
  rcases cauchyPDFReal_lower_right_tail x₀ hγ with ⟨R₁, _, hR₁⟩
  rcases eventually_inv_le_const_mul_exp_div_sq ht hconst_pos with ⟨R₂, hR₂_one, hR₂⟩
  refine ⟨max R₁ R₂, ?_⟩
  intro x hx
  have hxR₁ : R₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxR₂ : R₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx_one : 1 ≤ x := le_trans hR₂_one hxR₂
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_one
  have hinv_lower : x⁻¹ ≤ ((γ : ℝ) / (5 * Real.pi)) * Real.exp (t * x) / x ^ (2 : ℕ) :=
    hR₂ x hxR₂
  have hpdf_lower :
      ((γ : ℝ) / (5 * Real.pi)) / x ^ 2 ≤ cauchyPDFReal x₀ γ x := hR₁ x hxR₁
  have hexp_nonneg : 0 ≤ Real.exp (t * x) := by positivity
  have hscaled :
      ((γ : ℝ) / (5 * Real.pi)) * Real.exp (t * x) / x ^ 2 ≤
        Real.exp (t * x) * cauchyPDFReal x₀ γ x := by
    have hmul_pdf := mul_le_mul_of_nonneg_left hpdf_lower hexp_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul_pdf
  have hpoint : x⁻¹ ≤ Real.exp (t * x) * cauchyPDFReal x₀ γ x :=
    le_trans hinv_lower hscaled
  have hpdf_nonneg : 0 ≤ cauchyPDFReal x₀ γ x := (cauchyPDF_pos x₀ hγ x).le
  have hright_nonneg : 0 ≤ Real.exp (t * x) * cauchyPDFReal x₀ γ x := by
    exact mul_nonneg hexp_nonneg hpdf_nonneg
  simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
    abs_of_nonneg hright_nonneg] using hpoint

/-- A positive tilt of a nondegenerate Cauchy law is not
exponentially integrable. -/
private lemma cauchyMeasure_not_mem_integrableExpSet_of_pos
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) {t : ℝ} (ht : 0 < t) :
    t ∉ integrableExpSet id (cauchyMeasure x₀ γ) := by
  intro ht_mem
  have hInt :
      Integrable (fun x : ℝ ↦ Real.exp (t * x) * cauchyPDFReal x₀ γ x) volume := by
    exact integrable_mul_cauchyPDFReal_of_mem_integrableExpSet x₀ hγ ht_mem
  rcases eventually_norm_inv_le_norm_exp_mul_cauchyPDFReal_right_tail x₀ hγ ht with ⟨R, hR⟩
  have hTail : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi R) volume := by
    -- Proof comment: on the right tail, the tilted Cauchy density dominates `x ↦ x⁻¹`.
    change Integrable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Set.Ioi R))
    refine Integrable.mono (hInt.restrict) ?_ ?_
    · exact measurable_inv.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hR x hx.le
  exact not_integrableOn_Ioi_inv (a := R) hTail

/-- A negative tilt of a nondegenerate Cauchy law is not
exponentially integrable. -/
private lemma cauchyMeasure_not_mem_integrableExpSet_of_neg
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) {t : ℝ} (ht : t < 0) :
    t ∉ integrableExpSet id (cauchyMeasure x₀ γ) := by
  intro ht_mem
  have hInt :
      Integrable (fun x : ℝ ↦ Real.exp (t * x) * cauchyPDFReal x₀ γ x) volume := by
    exact integrable_mul_cauchyPDFReal_of_mem_integrableExpSet x₀ hγ ht_mem
  have hReflected :
      Integrable (fun x : ℝ ↦ Real.exp ((-t) * x) * cauchyPDFReal (-x₀) γ x) volume := by
    -- Proof comment: compose the weighted density with `x ↦ -x` and simplify the Cauchy center.
    have hComp := MeasurePreserving.integrable_comp_of_integrable
      (Measure.measurePreserving_neg (volume : Measure ℝ)) hInt
    refine hComp.congr (ae_of_all _ fun x ↦ ?_)
    have hPDF : cauchyPDFReal x₀ γ (-x) = cauchyPDFReal (-x₀) γ x := by
      simpa only [neg_neg] using cauchyPDFReal_neg_center_neg (-x₀) γ x
    change Real.exp (t * -x) * cauchyPDFReal x₀ γ (-x) =
      Real.exp ((-t) * x) * cauchyPDFReal (-x₀) γ x
    rw [hPDF, mul_neg, neg_mul]
  have hmem_neg : -t ∈ integrableExpSet id (cauchyMeasure (-x₀) γ) := by
    exact mem_integrableExpSet_of_integrable_mul_cauchyPDFReal (-x₀) hγ hReflected
  have hneg_pos : 0 < -t := by
    linarith
  exact cauchyMeasure_not_mem_integrableExpSet_of_pos (-x₀) hγ hneg_pos hmem_neg

/-- The exponential-integrability domain of a nondegenerate Cauchy law
is exactly `{0}`. -/
lemma integrableExpSet_id_cauchyMeasure
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) :
    integrableExpSet id (cauchyMeasure x₀ γ) = ({0} : Set ℝ) := by
  ext t
  constructor
  · intro ht
    -- Proof comment: every nonzero tilt is excluded by one of the two sign-specific obstructions.
    by_cases hzero : t = 0
    · simp [hzero]
    · rcases lt_or_gt_of_ne hzero with ht_neg | ht_pos
      · exact False.elim (cauchyMeasure_not_mem_integrableExpSet_of_neg x₀ hγ ht_neg ht)
      · exact False.elim (cauchyMeasure_not_mem_integrableExpSet_of_pos x₀ hγ ht_pos ht)
  · intro ht
    -- Proof comment: at `t = 0`, the exponential weight is the constant function `1`.
    rcases Set.mem_singleton_iff.mp ht with rfl
    simp [integrableExpSet]

/-- At the origin, the extended logarithmic moment-generating function of a Cauchy law
equals `0` for every location and scale. -/
theorem extendedCgf_id_cauchyMeasure_zero
    (x₀ : ℝ) (γ : NNReal) :
    Λ(id; cauchyMeasure x₀ γ) 0 = 0 := by
  -- Proof comment: at `t = 0`, the exponential tilt is the constant function `1`, so `Λ`
  -- agrees with the normalized cumulant-generating function.
  rw [extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet
    (X := id) (P := cauchyMeasure x₀ γ)]
  · simp
  · simp [integrableExpSet]

-- Proof sketch: for every nonzero `t`, one of the tails of `exp (t x)` against a nondegenerate
-- Cauchy density is nonintegrable, so the extended logarithmic moment-generating
-- function takes the value `⊤`.
/-- Away from the origin, the extended logarithmic moment-generating function of a
nondegenerate Cauchy law equals `⊤`. -/
theorem extendedCgf_id_cauchyMeasure_eq_top
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    Λ(id; cauchyMeasure x₀ γ) t = ⊤ := by
  apply extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet
  simpa only [integrableExpSet_id_cauchyMeasure x₀ hγ, Set.mem_singleton_iff] using ht

end ProbabilityTheory
