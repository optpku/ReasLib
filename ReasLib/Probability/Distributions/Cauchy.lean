/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cauchy density and its tails

For positive real scale, the centered Cauchy law is a probability measure
obtained by weighting Lebesgue measure by its density. The density is invariant
under simultaneous reflection of the center and the argument. For any center and
positive scale, the density is bounded below by `γ / (5 * π * x^2)` for sufficiently
large `|x|`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 1 and 23.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- For a positive real scale `a`, the centered Cauchy measure is volume weighted by
the Cauchy density with center zero and scale `Real.toNNReal a`. -/
theorem cauchyMeasure_eq_withDensity_of_pos {a : ℝ} (ha : 0 < a) :
    cauchyMeasure 0 (Real.toNNReal a) = volume.withDensity (cauchyPDF 0 (Real.toNNReal a)) :=
  cauchyMeasure_of_scale_ne_zero 0 (ne_of_gt (Real.toNNReal_pos.mpr ha))

/-- For a positive real scale `a`, the centered Cauchy measure with scale
`Real.toNNReal a` is a probability measure. -/
theorem cauchyMeasure_isProbabilityMeasure_of_pos {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (cauchyMeasure 0 (Real.toNNReal a)) :=
  inferInstance

/-- Reflecting both the center and the evaluation point leaves the
real Cauchy density unchanged. -/
lemma cauchyPDFReal_neg_center_neg (x₀ : ℝ) (γ : NNReal) (x : ℝ) :
    cauchyPDFReal (-x₀) γ (-x) = cauchyPDFReal x₀ γ x := by
  -- Proof comment: the Cauchy density depends on `x` only through the squared distance
  -- `(x - x₀)^2`.
  rw [cauchyPDFReal_def, cauchyPDFReal_def]
  rw [show (-x - -x₀) ^ 2 = (x - x₀) ^ 2 by ring]

/-- On a far right tail, a nondegenerate Cauchy density dominates a
fixed multiple of `x⁻²`. -/
lemma cauchyPDFReal_lower_right_tail
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x ≥ R, ((γ : ℝ) / (5 * Real.pi)) / x ^ 2 ≤ cauchyPDFReal x₀ γ x := by
  let R : ℝ := max 1 (max |x₀| γ)
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  have hx_one : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_one
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have habs_le : |x₀| ≤ x := by
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hgamma_le : (γ : ℝ) ≤ x := by
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have habs_sub : |x - x₀| ≤ (2 : ℝ) * x := by
    have htriangle : |x - x₀| ≤ x + |x₀| := by
      calc
        |x - x₀| ≤ |x| + |-x₀| := by
          simpa [sub_eq_add_neg] using abs_add_le x (-x₀)
        _ = x + |x₀| := by simp [abs_of_nonneg hx_pos.le]
    nlinarith
  have hsq_sub : (x - x₀) ^ 2 ≤ (4 : ℝ) * x ^ 2 := by
    have hsq :
        (x - x₀) ^ 2 ≤ (((2 : ℝ) * x) ^ 2) := by
      have hright_nonneg : 0 ≤ (2 : ℝ) * x := by positivity
      have habs_sub' : |x - x₀| ≤ |(2 : ℝ) * x| := by
        simpa [abs_of_nonneg hright_nonneg] using habs_sub
      exact sq_le_sq.mpr habs_sub'
    nlinarith [hsq]
  have hsq_gamma : (γ : ℝ) ^ 2 ≤ x ^ 2 := by
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg γ.coe_nonneg, abs_of_pos hx_pos] using hgamma_le)
  have hdenom_le : (x - x₀) ^ 2 + (γ : ℝ) ^ 2 ≤ 5 * x ^ 2 := by
    nlinarith [hsq_sub, hsq_gamma]
  have hdenom_mul :
      Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2) ≤ (5 * Real.pi) * x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdenom_le Real.pi_pos.le
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hgamma_ne : (γ : ℝ) ≠ 0 := by
    exact_mod_cast hγ
  have hpi_denom_pos : 0 < Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2) := by
    have hgamma_sq_pos : 0 < (γ : ℝ) ^ 2 := sq_pos_of_ne_zero hgamma_ne
    exact mul_pos Real.pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hgamma_sq_pos)
  have hinv :
      1 / ((5 * Real.pi) * x ^ 2) ≤
        1 / (Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2)) := by
    refine one_div_le_one_div_of_le hpi_denom_pos hdenom_mul
  have hmul :
      (γ : ℝ) * (1 / ((5 * Real.pi) * x ^ 2)) ≤
        (γ : ℝ) * (1 / (Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2))) := by
    have hgamma_nonneg : 0 ≤ (γ : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hinv hgamma_nonneg
  have hx_sq_ne : x ^ 2 ≠ 0 := by positivity
  have hleft :
      ((γ : ℝ) / (5 * Real.pi)) / x ^ 2 = (γ : ℝ) * (1 / ((5 * Real.pi) * x ^ 2)) := by
    field_simp [hx_sq_ne, Real.pi_ne_zero]
  have hright :
      (γ : ℝ) * (1 / (Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2))) =
        cauchyPDFReal x₀ γ x := by
    rw [cauchyPDFReal_def]
    simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
    ring
  have hresult : ((γ : ℝ) / (5 * Real.pi)) / x ^ 2 ≤ cauchyPDFReal x₀ γ x := by
    rw [hleft, ← hright]
    exact hmul
  simpa using hresult

/-- On a far left tail, a nondegenerate Cauchy density dominates a fixed multiple of `x⁻²`. -/
lemma cauchyPDFReal_lower_left_tail
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x ≤ -R, ((γ : ℝ) / (5 * Real.pi)) / x ^ 2 ≤ cauchyPDFReal x₀ γ x := by
  rcases cauchyPDFReal_lower_right_tail (-x₀) hγ with ⟨R, hR_pos, hR⟩
  refine ⟨R, hR_pos, ?_⟩
  intro x hx
  -- Proof comment: reflect the right-tail estimate for center `-x₀` through `x ↦ -x`.
  have hnegx_ge : R ≤ -x := by linarith
  simpa only [neg_sq, cauchyPDFReal_neg_center_neg] using hR (-x) hnegx_ge

end ProbabilityTheory
