/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chernoff bounds

For a real random variable, the probability that its absolute value exceeds a
threshold is bounded by the sum of the upper-tail bounds for the variable and
its negative. With a nonnegative exponential parameter and both exponentials
integrable, this gives the common exponential factor times the sum of the two
moment-generating functions. A quadratic bound on the cumulant-generating
function gives an optimized one-sided Gaussian tail estimate. A local quadratic
bound gives one-sided and two-sided Bernstein inequalities.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Combine the upper tails of `X` and `-X` into a two-sided
exponential-Markov bound for `|X|`. -/
lemma measure_abs_ge_le_exp_mul_mgf_add_mgf_neg {X : Ω → ℝ} {ε t : ℝ}
    (ht : 0 ≤ t) (hXt : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hXneg_t : Integrable (fun ω ↦ Real.exp (t * (-X ω))) μ) :
    μ.real {ω | ε ≤ |X ω|} ≤ Real.exp (-t * ε) * (mgf X μ t + mgf (-X) μ t) := by
  let A : Set Ω := {ω | ε ≤ X ω}
  let B : Set Ω := {ω | ε ≤ -X ω}
  have hsub : {ω | ε ≤ |X ω|} ⊆ A ∪ B := by
    intro ω hω
    by_cases hx : 0 ≤ X ω
    · left
      simpa [A, abs_of_nonneg hx, hx] using hω
    · right
      have hx' : X ω < 0 := lt_of_not_ge hx
      simpa [B, abs_of_neg hx', hx'.le] using hω
  have hA :
      μ.real A ≤ Real.exp (-t * ε) * mgf X μ t := by
    simpa [A] using measure_ge_le_exp_mul_mgf (X := X) (μ := μ) (t := t) ε ht hXt
  have hB :
      μ.real B ≤ Real.exp (-t * ε) * mgf (-X) μ t := by
    simpa [B] using measure_ge_le_exp_mul_mgf (X := -X) (μ := μ) (t := t) ε ht hXneg_t
  calc
    μ.real {ω | ε ≤ |X ω|} ≤ μ.real (A ∪ B) := MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := MeasureTheory.measureReal_union_le A B
    _ ≤ Real.exp (-t * ε) * mgf X μ t + Real.exp (-t * ε) * mgf (-X) μ t := by
      gcongr
    _ = Real.exp (-t * ε) * (mgf X μ t + mgf (-X) μ t) := by ring

end ProbabilityTheory

open Real

variable {Ω : Type*} [MeasurableSpace Ω] in
/-- If all exponential tilts are integrable and the CGF is bounded by `t²σ²/2`
for a positive scale `σ`, the probability of exceeding a positive threshold `u`
(including equality) is at most `exp(-u²/(2σ²))`. -/
theorem chernoff_bound_subGaussian {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u)
    (h_sgb : ∀ t : ℝ, ProbabilityTheory.cgf X μ t ≤ t^2 * σ^2 / 2)
    (h_int : ∀ t : ℝ, Integrable (fun ω => exp (t * X ω)) μ) :
    (μ {ω | u ≤ X ω}).toReal ≤ exp (-u^2 / (2 * σ^2)) := by
  -- Choose optimal t = u/σ²
  set t_opt := u / σ^2 with ht_def
  have ht_pos : 0 < t_opt := div_pos hu (sq_pos_of_pos hσ)
  have ht_nonneg : 0 ≤ t_opt := le_of_lt ht_pos
  -- Apply Chernoff bound
  have h1 : (μ {ω | u ≤ X ω}).toReal ≤ exp (-t_opt * u + ProbabilityTheory.cgf X μ t_opt) :=
    ProbabilityTheory.measure_ge_le_exp_cgf u ht_nonneg (h_int t_opt)
  have h2 : ProbabilityTheory.cgf X μ t_opt ≤ t_opt^2 * σ^2 / 2 := h_sgb t_opt
  have h3 : -t_opt * u + t_opt^2 * σ^2 / 2 = -u^2 / (2 * σ^2) := by
    rw [ht_def]
    field_simp
    ring
  calc (μ {ω | u ≤ X ω}).toReal
    _ ≤ exp (-t_opt * u + ProbabilityTheory.cgf X μ t_opt) := h1
    _ ≤ exp (-t_opt * u + t_opt^2 * σ^2 / 2) := exp_le_exp.mpr (by linarith)
    _ = exp (-u^2 / (2 * σ^2)) := congrArg exp h3

open ProbabilityTheory

/-- A one-sided Bernstein inequality for a quadratic CGF bound and integrable
exponential tilts on the closed interval `|l| ≤ (2 * C * b)⁻¹`. The decay
rate is proportional to the minimum of `t² / v` and `t / b`. -/
theorem bernstein_one_sided_of_cgf_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {v b C t : ℝ}
    (hC : 0 < C) (hv : 0 < v) (hb : 0 < b)
    (hcgf : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ → cgf Y μ l ≤ C * l ^ 2 * v)
    (hint : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
      Integrable (fun ω => exp (l * Y ω)) μ) (ht : 0 ≤ t) :
    (μ {ω | t ≤ Y ω}).toReal ≤
      exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · calc (μ {ω | 0 ≤ Y ω}).toReal
      _ ≤ (1 : ℝ) := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      _ = exp (-(1 / (4 * C)) * min (0 ^ 2 / v) (0 / b)) := by simp
  · set l : ℝ := min (t / (2 * C * v)) ((2 * C * b)⁻¹) with hl_def
    have hden_v : 0 < 2 * C * v := by positivity
    have hden_b : 0 < 2 * C * b := by positivity
    have hl_nonneg : 0 ≤ l := by
      rw [hl_def]
      exact le_min (div_nonneg ht (le_of_lt hden_v)) (inv_nonneg.mpr (le_of_lt hden_b))
    have hl_domain : |l| ≤ (2 * C * b)⁻¹ := by
      rw [abs_of_nonneg hl_nonneg, hl_def]
      exact min_le_right _ _
    have hl_le_v : l ≤ t / (2 * C * v) := by
      rw [hl_def]
      exact min_le_left _ _
    have hl_mul_le_t : l * (2 * C * v) ≤ t := by
      rwa [le_div_iff₀ hden_v] at hl_le_v
    have hquad_le : C * l ^ 2 * v ≤ l * t / 2 := by
      nlinarith [hl_mul_le_t, hl_nonneg, hC.le, hv.le]
    have h_exp_to_half : -l * t + C * l ^ 2 * v ≤ -(l * t / 2) := by
      linarith
    have h_rate :
        l * t / 2 = (1 / (4 * C)) * min (t ^ 2 / v) (t / b) := by
      by_cases hcase : t / (2 * C * v) ≤ (2 * C * b)⁻¹
      · have htb_le_v : t * b ≤ v := by
          rw [inv_eq_one_div] at hcase
          rw [div_le_div_iff₀ hden_v hden_b] at hcase
          nlinarith [hcase, hC, hb]
        have hmin : min (t ^ 2 / v) (t / b) = t ^ 2 / v := by
          rw [min_eq_left]
          rw [div_le_div_iff₀ hv hb]
          nlinarith [htb_le_v, ht_pos]
        rw [hl_def, min_eq_left hcase, hmin]
        field_simp [hC.ne', hv.ne']
        ring
      · have hcase' : (2 * C * b)⁻¹ ≤ t / (2 * C * v) := le_of_not_ge hcase
        have hv_le_tb : v ≤ t * b := by
          rw [inv_eq_one_div] at hcase'
          rw [div_le_div_iff₀ hden_b hden_v] at hcase'
          nlinarith [hcase', hC, hv]
        have hmin : min (t ^ 2 / v) (t / b) = t / b := by
          rw [min_eq_right]
          rw [div_le_div_iff₀ hb hv]
          nlinarith [hv_le_tb, ht_pos]
        rw [hl_def, min_eq_right hcase', hmin]
        field_simp [hC.ne', hb.ne']
        ring
    have h_chernoff := ProbabilityTheory.measure_ge_le_exp_cgf t hl_nonneg (hint l hl_domain)
    calc (μ {ω | t ≤ Y ω}).toReal
      _ ≤ exp (-l * t + cgf Y μ l) := h_chernoff
      _ ≤ exp (-l * t + C * l ^ 2 * v) := by
        exact exp_le_exp.mpr (by linarith [hcgf l hl_domain])
      _ ≤ exp (-(l * t / 2)) := exp_le_exp.mpr h_exp_to_half
      _ = exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) := by
        rw [h_rate]
        ring_nf

/-- A two-sided Bernstein inequality for the absolute value, under a local
quadratic CGF bound and exponential integrability on the same tilt interval. -/
theorem bernstein_two_sided_of_cgf_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {v b C t : ℝ}
    (hC : 0 < C) (hv : 0 < v) (hb : 0 < b)
    (hcgf : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ → cgf Y μ l ≤ C * l ^ 2 * v)
    (hint : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
      Integrable (fun ω => exp (l * Y ω)) μ) (ht : 0 ≤ t) :
    (μ {ω | t ≤ |Y ω|}).toReal ≤
      2 * exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) := by
  have hpos := bernstein_one_sided_of_cgf_bound hC hv hb hcgf hint ht
  have hcgf_neg :
      ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
        cgf (fun ω => -Y ω) μ l ≤ C * l ^ 2 * v := by
    intro l hl
    have h_eq : cgf (fun ω => -Y ω) μ l = cgf Y μ (-l) := by
      unfold cgf mgf
      congr 1
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      ring
    rw [h_eq]
    have hl' : |-l| ≤ (2 * C * b)⁻¹ := by simpa [abs_neg] using hl
    simpa using hcgf (-l) hl'
  have hint_neg : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
      Integrable (fun ω => exp (l * (-Y ω))) μ := by
    intro l hl
    convert hint (-l) (by simpa [abs_neg] using hl) using 1
    ext ω
    ring_nf
  have hneg := bernstein_one_sided_of_cgf_bound hC hv hb hcgf_neg hint_neg ht
  have h_subset :
      {ω | t ≤ |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (Y ω) with hY | hY
    · left
      simpa [abs_of_nonneg hY] using hω
    · right
      simpa [abs_of_neg hY] using hω
  calc (μ {ω | t ≤ |Y ω|}).toReal
      ≤ (μ ({ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω})).toReal := by
        exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono h_subset)
    _ ≤ (μ {ω | t ≤ Y ω}).toReal + (μ {ω | t ≤ -Y ω}).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
          (measure_union_le _ _)
    _ ≤ exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) +
        exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) := by
        exact add_le_add hpos hneg
    _ = 2 * exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) := by ring
