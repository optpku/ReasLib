/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ZetaOrder
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Zero-free regions and rectangular bounds for the logarithmic derivative

The width exponent `n` can be zero. This includes a fixed half-strip as
well as the classical region of width proportional to `1 / log |t|`.
The bound on the left edge is uniform right down to the real axis since
removing the pole costs at most the reciprocal of the strip width.
-/

open Complex Set

theorem Real.one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hx)

namespace riemannZeta

local notation "ζ" => riemannZeta

/-- Quantitative hypotheses on zeta. The growth exponent dominates the
width exponent, so that the same power of log controls the pole term. -/
structure LogDerivRegion (A n m : ℝ) : Prop where
  width : A ∈ Ioc 0 (1 / 2)
  nonneg : 0 ≤ n
  growth : n ≤ m
  low : ∀ z : ℂ, |z.im| ≤ 3 → 1 - A ≤ z.re → ζ z ≠ 0
  high : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 3 ≤ |z.im| →
    1 - A / Real.log |z.im| ^ n ≤ z.re →
      ζ z ≠ 0 ∧ ‖logDeriv ζ z‖ ≤ C * Real.log |z.im| ^ m

namespace LogDerivRegion

variable {A n m : ℝ} (h : LogDerivRegion A n m)

include h

theorem left_edge {T : ℝ} (hT : 3 ≤ T) :
    1 - A / Real.log T ^ n ∈ Ico (1 / 2 : ℝ) 1 := by
  have hL := Real.one_le_rpow (Real.one_lt_log_of_three_le hT).le h.nonneg
  have hA := h.width.1
  have ha := div_le_self hA.le hL
  exact ⟨by linarith [h.width.2], sub_lt_self _ (div_pos hA (zero_lt_one.trans_le hL))⟩

/-- A single constant controls both horizontal edges and the entire left
edge. The rectangle is holomorphic off the pole. -/
theorem exists_edge_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
    let a := 1 - A / Real.log T ^ n
    DifferentiableOn ℂ (logDeriv ζ) (Icc a 2 ×ℂ Icc (-T) T \ {1}) ∧
      ∀ z : ℂ, z.re ∈ Icc a 2 → |z.im| ≤ T →
      z.re = a ∨ |z.im| = T → ‖logDeriv ζ z‖ ≤ C * Real.log T ^ m := by
  let K := Icc (1-A) 2 ×ℂ Icc (-3) 3
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB, hb⟩ := exists_logDeriv_bound_on_compact hK fun z hz ↦
    h.low z (abs_le.mpr (mem_reProdIm.mp hz).2) (mem_reProdIm.mp hz).1.1
  obtain ⟨D, hD, hd⟩ := h.high
  have hA := h.width.1
  have hm := h.nonneg.trans h.growth
  refine ⟨max D (A⁻¹ + B), hD.trans_le (le_max_left ..), fun T hT ↦ ?_⟩
  intro a
  have hL := (Real.one_lt_log_of_three_le hT).le
  have hN := Real.one_le_rpow hL h.nonneg
  have hM := Real.one_le_rpow hL hm
  have h₀ : 1 - A ≤ a := sub_le_sub_left (div_le_self hA.le hN) _
  have hh (z : ℂ) (h₁ : a ≤ z.re) (ht : |z.im| ≤ T) (hi : 3 ≤ |z.im|) :
      ζ z ≠ 0 ∧ ‖logDeriv ζ z‖ ≤ D * Real.log T ^ m := by
    have hi₀ : 0 < |z.im| := by linarith
    have hi₁ := zero_lt_one.trans (Real.one_lt_log_of_three_le hi)
    have hien := Real.rpow_le_rpow hi₁.le (Real.log_le_log hi₀ ht) h.nonneg
    have hσ : 1 - A / Real.log |z.im| ^ n ≤ z.re :=
      le_trans (sub_le_sub_left
        (div_le_div_of_nonneg_left hA.le (Real.rpow_pos_of_pos hi₁ _) hien) _) h₁
    obtain ⟨hne, hbound⟩ := hd z hi hσ
    exact ⟨hne, hbound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hi₁.le (Real.log_le_log hi₀ ht) hm) hD.le)⟩
  constructor
  · rintro z ⟨hz, hn⟩
    obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
    have hnz : ζ z ≠ 0 := by
      rcases le_total 3 |z.im| with hi | hi
      · exact (hh z hre.1 (abs_le.mpr him) hi).1
      · exact h.low z hi (h₀.trans hre.1)
    have ha := analyticOn_riemannZeta z (show z ≠ 1 from hn)
    exact (ha.deriv.div ha hnz).differentiableAt.differentiableWithinAt
  intro z hz ht hside
  rcases le_or_gt 3 |z.im| with hi | hi
  · exact (hh z hz.1 ht hi).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (zero_le_one.trans hM))
  have he := hside.resolve_right (hi.trans_le hT).ne
  have hdist : A / Real.log T ^ n ≤ ‖z - 1‖ := by
    have h := neg_le_abs (z - 1).re |>.trans (abs_re_le_norm _)
    rw [sub_re, one_re, he] at h
    unfold a at h
    linarith
  have hpos := div_pos hA (zero_lt_one.trans_le hN)
  have hn := sub_ne_zero.mp (norm_pos_iff.mp (hpos.trans_le hdist))
  have hmem : z ∈ K := ⟨⟨h₀.trans hz.1, hz.2⟩, abs_le.mp hi.le⟩
  refine (hb z hmem hn).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right ..) (zero_le_one.trans hM)))
  rw [add_mul]
  apply add_le_add _ (le_mul_of_one_le_right hB hM)
  refine ((inv_le_inv₀ (hpos.trans_le hdist) hpos).mpr hdist).trans ?_
  rw [inv_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL h.growth) (by positivity)

end LogDerivRegion

end riemannZeta

/-- Standard parameterization by the reciprocal coefficient of the
logarithmic width. -/
def riemannZeta.classicalZeroFree (R : ℝ) : Prop :=
  ∀ σ t : ℝ, 3 ≤ t → 1 - 1 / (R * Real.log t) ≤ σ →
    riemannZeta (σ + t * I) ≠ 0

/-- The high part of a logarithmic region gives the classical parameter
used in explicit estimates, independently of the growth exponent. -/
theorem riemannZeta.LogDerivRegion.classicalZeroFree {A m : ℝ}
    (h : LogDerivRegion A 1 m) : riemannZeta.classicalZeroFree A⁻¹ := by
  intro σ t ht hσ
  obtain ⟨_, _, hh⟩ := h.high
  have habs : |(σ + t * I).im| = t := by simp [abs_of_pos (show 0 < t by linarith)]
  apply (hh (σ + t * I) (habs.symm ▸ ht) ?_).1
  rw [habs, Real.rpow_one]
  simpa [one_div, mul_inv_rev, div_eq_mul_inv, mul_comm] using hσ
