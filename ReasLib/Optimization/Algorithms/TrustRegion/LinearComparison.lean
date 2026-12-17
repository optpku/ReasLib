/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, Lemma 6.1.3 and inequality (13.6.27).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The linear part of a trust-region quadratic at a minimizer

For a feasible trial `y`, comparison at `y` suffices when the minimizing step `d`
has smaller norm. Otherwise use the chord through `y` parallel to `d` in the ball
of radius `‖d‖`. At one of its ends the mixed term has the right sign. This
avoids any sign assumption on the curvature in the direction `d`.
-/

public section

namespace TrustRegion

private theorem chord_parameter {a b c : ℝ} (ha : 0 < a) (hc : c ≤ a) (k : ℝ) :
    ∃ t : ℝ, a * t ^ 2 + 2 * b * t + c = a ∧ t * k ≤ 0 := by
  let r := Real.sqrt (b ^ 2 + a * (a - c))
  have hr : r ^ 2 = b ^ 2 + a * (a - c) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg b) (mul_nonneg ha.le (sub_nonneg.mpr hc)))
  have hr' : |b| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg ha.le (sub_nonneg.mpr hc)))
  rcases le_total 0 k with hk | hk
  · refine ⟨(-b - r) / a, ?_, mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((neg_le_abs b).trans hr')) ha.le) hk⟩
    field_simp
    linear_combination hr
  · refine ⟨(r - b) / a, ?_, mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr ((le_abs_self b).trans hr')) ha.le) hk⟩
    field_simp
    linear_combination hr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compare the linear part at a global minimizer on a subspace intersected
with a ball with the value at any trial, up to a quadratic penalty. Only a
bound on the absolute value of the quadratic form is required. -/
theorem linear_le_trial_add_norm_sq {T : Submodule ℝ E} {g d y : E} {H : E →ₗ[ℝ] E}
    {L Δ : ℝ} (hL : 0 ≤ L) (hQ : ∀ x, |inner ℝ x (H x)| ≤ L * ‖x‖ ^ 2)
    (hd : d ∈ T) (hΔ : ‖d‖ ≤ Δ)
    (hopt : ∀ z ∈ T, ‖z‖ ≤ Δ →
      inner ℝ g d + (1 / 2 : ℝ) * inner ℝ d (H d) ≤
        inner ℝ g z + (1 / 2 : ℝ) * inner ℝ z (H z))
    (hy : y ∈ T) (hY : ‖y‖ ≤ Δ) :
    inner ℝ g d ≤ inner ℝ g y + L * ‖y‖ ^ 2 := by
  have hdq := (abs_le.mp (hQ d)).1
  have hyq := (abs_le.mp (hQ y)).2
  rcases le_or_gt ‖d‖ ‖y‖ with he | he
  · have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hL
    linarith only [hopt y hy hY, hle, hdq, hyq]
  have ha : 0 < ‖d‖ ^ 2 := pow_pos ((norm_nonneg y).trans_lt he) _
  have hc : ‖y‖ ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he.le _
  obtain ⟨t, ht, hk⟩ := chord_parameter (b := inner ℝ y d) ha hc
    (‖d‖ ^ 2 * (inner ℝ g d +
        (inner ℝ y (H d) + inner ℝ d (H y)) / 2) -
      inner ℝ y d * inner ℝ d (H d))
  have hnorm : ‖y + t • d‖ = ‖d‖ := by
    have hsq : ‖y + t • d‖ ^ 2 = ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linear_combination ht
    nlinarith [norm_nonneg (y + t • d), norm_nonneg d]
  have h := hopt _ (T.add_mem hy (T.smul_mem t hd)) (hnorm.le.trans hΔ)
  simp only [map_add, map_smul, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left] at h
  apply le_of_mul_le_mul_left _ ha
  linear_combination ‖d‖ ^ 2 * h + hk + ‖y‖ ^ 2 / 2 * hdq + ‖d‖ ^ 2 / 2 * hyq +
    inner ℝ d (H d) / 2 * ht

/-- A Cauchy decrease in the linear part for an approximate projected
gradient `p`. The mismatch of size at most `L * D` costs at most `L * D²`.
The result includes singular and indefinite quadratic models. -/
theorem linear_cauchy_decrease_of_pairing {T : Submodule ℝ E} {g d p : E}
    {H : E →ₗ[ℝ] E} {L D Δ : ℝ} (hL : 0 ≤ L)
    (hQ : ∀ x, |inner ℝ x (H x)| ≤ L * ‖x‖ ^ 2)
    (hd : d ∈ T) (hΔ : ‖d‖ ≤ Δ)
    (hopt : ∀ z ∈ T, ‖z‖ ≤ Δ →
      inner ℝ g d + (1 / 2 : ℝ) * inner ℝ d (H d) ≤
        inner ℝ g z + (1 / 2 : ℝ) * inner ℝ z (H z))
    (hp : p ∈ T) (hpair : ‖p‖ ^ 2 - L * D * ‖p‖ ≤ inner ℝ g p) :
    (1 / 4 : ℝ) * ‖p‖ * min Δ (‖p‖ / (2 * L)) ≤ -inner ℝ g d + L * D ^ 2 := by
  let t := min Δ (‖p‖ / (2 * L))
  have ht : 0 ≤ t := le_min ((norm_nonneg _).trans hΔ) (by positivity)
  have hcurv : 2 * L * t ≤ ‖p‖ := by
    rcases hL.eq_or_lt with h0 | hpos
    · simp [← h0]
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * L)).mp (min_le_right _ _)
  let y := (-(t / ‖p‖)) • p
  have hy : y ∈ T := T.smul_mem _ hp
  have hy' : ‖y‖ ≤ t := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rcases (norm_nonneg p).eq_or_lt with h0 | hpos
    · simpa [← h0] using ht
    · exact le_of_eq (div_mul_cancel₀ t hpos.ne')
  have hlin : inner ℝ g y ≤ -t * ‖p‖ + t * (L * D) := by
    dsimp [y]
    rw [real_inner_smul_right]
    rcases (norm_nonneg p).eq_or_lt with h0 | hpos
    · have htz : t = 0 := le_antisymm (by
        apply (min_le_right _ _).trans
        simp [← h0]) ht
      simp [htz]
    · calc
        _ ≤ -(t / ‖p‖) * (‖p‖ ^ 2 - L * D * ‖p‖) :=
          mul_le_mul_of_nonpos_left hpair (by exact neg_nonpos.mpr (by positivity))
        _ = _ := by field_simp; ring
  have h := linear_le_trial_add_norm_sq hL hQ hd hΔ hopt hy (hy'.trans (min_le_left _ _))
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy' 2) hL
  have hdif := mul_nonneg hL (sq_nonneg (t - D))
  have hcost := mul_le_mul_of_nonneg_right hcurv ht
  change 1 / 4 * ‖p‖ * t ≤ _
  linarith only [h, hlin, hm, hdif, hcost, mul_nonneg hL (sq_nonneg D)]

end TrustRegion
