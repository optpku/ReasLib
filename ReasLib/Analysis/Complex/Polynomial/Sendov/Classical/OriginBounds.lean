/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.Analysis.SpecialFunctions.QuadraticIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The classical Sendov origin inequality

A chord Beta integral and a cubic-weighted remainder bound the linear moment of the
normalized quadratic. When the endpoint lies below one, this bound turns the raw
origin inequality into a lower bound for a scaled sum of endpoint and moment terms.
-/

public section

namespace Sendov.Classical

open MeasureTheory

variable {n : ℕ} {a x t α : ℝ}

/-- For `n ≥ 5`, `0 < a < 1`, `x² ≤ 1`, and `t ∈ [0, 1]`, the
normalized quadratic to the power `(n - 2) / 2` is bounded by the chord
power of exponent `n - 2` and the square-completion remainder of exponent
`(n - 4) / 2`. -/
lemma beta_split (hn : 5 ≤ n) (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)
      ≤ (1 - a * x * t) ^ ((n : ℝ) - 2)
        + ((n : ℝ) - 2) / 2 * (a ^ 2 * t ^ 2 * (1 - x ^ 2))
          * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfeas : (a * x) ^ 2 ≤ a ^ 2 := by
    simpa only [mul_pow, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have hx1 : x ≤ 1 := by nlinarith only [hx, sq_nonneg (x - 1)]
  have hax1 : a * x ≤ 1 := (mul_le_of_le_one_right ha.le hx1).trans ha1.le
  have hchord : 0 ≤ 1 - a * x * t := by
    apply sub_nonneg.mpr
    rcases le_or_gt 0 (a * x) with hax | hax
    · exact (mul_le_of_le_one_right hax ht1).trans hax1
    · exact (mul_nonpos_of_nonpos_of_nonneg hax.le ht0).trans zero_le_one
  have hr : (1 : ℝ) ≤ ((n : ℝ) - 2) / 2 := by linarith
  have h := Real.normalizedQuadratic_rpow_le_chord_add hfeas hchord hr
  have hrem : a ^ 2 - (a * x) ^ 2 = a ^ 2 * (1 - x ^ 2) := by ring
  have hcoeff : (a ^ 2 * (1 - x ^ 2)) * t ^ 2 = a ^ 2 * t ^ 2 * (1 - x ^ 2) := by ring
  rw [show 2 * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 by ring,
    show ((n : ℝ) - 2) / 2 - 1 = ((n : ℝ) - 4) / 2 by ring, hrem, hcoeff] at h
  exact h

/-- For `n ≥ 5`, `0 < a < 1`, `x² ≤ 1`, and `0 < a * x`, the linear
moment on `[0, 1]` is bounded by the chord Beta value and a cubic
moment at exponent `(n - 4) / 2` weighted by `((n - 2) / 2) * a² * (1 - x²)`. -/
lemma integral_beta_split (hn : 5 ≤ n) (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (hax : 0 < a * x) :
    (∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2))
      ≤ 1 / ((a * x) ^ 2 * (((n : ℝ) - 1) * (n : ℝ)))
        + ((n : ℝ) - 2) / 2 * (a ^ 2 * (1 - x ^ 2))
          * ∫ t in (0 : ℝ)..1, t ^ 3 * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfeas : (a * x) ^ 2 ≤ a ^ 2 := by
    simpa only [mul_pow, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have hx1 : x ≤ 1 := by nlinarith only [hx, sq_nonneg (x - 1)]
  have hax1 : a * x ≤ 1 := (mul_le_of_le_one_right ha.le hx1).trans ha1.le
  have hr : (1 : ℝ) ≤ ((n : ℝ) - 2) / 2 := by linarith
  have h := Real.integral_mul_normalizedQuadratic_le_chord_add hfeas hax hax1 hr
  have hrem : a ^ 2 - (a * x) ^ 2 = a ^ 2 * (1 - x ^ 2) := by ring
  rw [show 2 * (((n : ℝ) - 2) / 2) + 1 = (n : ℝ) - 1 by ring,
    show 2 * (((n : ℝ) - 2) / 2) + 2 = (n : ℝ) by ring,
    show ((n : ℝ) - 2) / 2 - 1 = ((n : ℝ) - 4) / 2 by ring, hrem] at h
  exact h

/-- For `n ≥ 5`, `0 < a < 1`, `x² ≤ 1`, and positive
`α = M n * (1 - a²) / 2`, the raw origin inequality and the strict endpoint
bound `β(1) < 1` give a lower bound of one for the sum of four rational
terms and the scaled cubic moment of `β(t) = Real.normalizedQuadratic (a * x) (a ^ 2) t`. -/
theorem one_le_of_origin (hn : 5 ≤ n) (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (hα : α = M n * (1 - a ^ 2) / 2) (hα0 : 0 < α)
    (hB1lt : Real.normalizedQuadratic (a * x) (a ^ 2) 1 < 1)
    (horigin : 2 * α + a * x ≤ (1 - x ^ 2) / (2 * M n)
      + a ^ 2 * n * M n * ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) :
    1 ≤ Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (2 * α * (1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1))
      + Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α)
      + 1 / (2 * M n)
      + Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α * M n)
      + (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) *
          Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α)
        * ∫ t in (0 : ℝ)..1, t ^ 3 *
            Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2) := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM : (0 : ℝ) < M n := M_pos hn2
  have hMn : M n = (n : ℝ) - 1 := rfl
  set B1 : ℝ := Real.normalizedQuadratic (a * x) (a ^ 2) 1 with hB1def
  change B1 < 1 at hB1lt
  set I3 : ℝ := ∫ t in (0 : ℝ)..1, t ^ 3 *
    Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2) with hI3def
  -- `1 - β(1) = 2ax - a²`, so `β(1) < 1` gives `ax > 0`
  have hB1eq : B1 = 1 - 2 * (a * x) + a ^ 2 := by rw [hB1def, Real.normalizedQuadratic_one]
  have hax : 0 < a * x := by linarith only [hB1lt, hB1eq, sq_nonneg a]
  have hxpos : 0 < x := pos_of_mul_pos_right hax ha.le
  have hfeas : (a * x) ^ 2 ≤ a ^ 2 := by
    simpa only [mul_pow, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  -- `x² ≥ 1 - β(1)`, which is `(x-a)² ≥ 0`
  have hxsq : 1 - B1 ≤ x ^ 2 := by
    rw [hB1eq]
    nlinarith only [sq_nonneg (x - a)]
  have hinv : 1 / x ^ 2 ≤ 1 / (1 - B1) := by
    apply one_div_le_one_div_of_le (by linarith) hxsq
  have hone_sub : 1 - x ^ 2 ≤ B1 := by linarith
  -- Bound the cubic moment from below by zero.
  have hsplit := integral_beta_split hn ha ha1 hx hax
  have hI3nn : (0 : ℝ) ≤ I3 := by
    rw [hI3def]
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro u hu
    exact mul_nonneg (pow_nonneg hu.1 3)
      (Real.rpow_nonneg (Real.normalizedQuadratic_nonneg hfeas u) _)
  -- Scale the moment bound by `a² n M` and simplify its Beta term to `1/x²`.
  have hcoef : (0 : ℝ) ≤ a ^ 2 * n * M n := by positivity
  have hbeta_simp : a ^ 2 * (n : ℝ) * M n
      * (1 / ((a * x) ^ 2 * (((n : ℝ) - 1) * (n : ℝ)))) = 1 / x ^ 2 := by
    have hane : (a : ℝ) ≠ 0 := ha.ne'
    have hxne : (x : ℝ) ≠ 0 := hxpos.ne'
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    rw [hMn]
    field_simp [hane, hxne, hn1, hn0]
  have hkey : a ^ 2 * n * M n
        * (∫ t in (0 : ℝ)..1, t *
          Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2))
      ≤ 1 / x ^ 2 + (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) * (1 - x ^ 2) / 2 * I3 := by
    refine (mul_le_mul_of_nonneg_left hsplit hcoef).trans_eq ?_
    rw [mul_add, hbeta_simp, ← hI3def]
    ring
  have hax_eq : a * x = 1 - B1 / 2 - α / M n := mul_eq_one_sub_beta_half hn2 hα
  have hmain : 2 * α ≤ B1 / (1 - B1) + B1 / 2 + α / M n + B1 / (2 * M n)
      + (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) * B1 / 2 * I3 := by
    have hlast : (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) * (1 - x ^ 2) / 2 * I3
        ≤ (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) * B1 / 2 * I3 := by
      have hc : (0 : ℝ) ≤ (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) / 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
        positivity
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone_sub hc) hI3nn
      linarith only [hmul]
    have hfirst : (1 - x ^ 2) / (2 * M n) ≤ B1 / (2 * M n) := by
      apply div_le_div_of_nonneg_right hone_sub (by positivity)
    have hne1 : (1 : ℝ) - B1 ≠ 0 := by linarith
    have hrec : 1 / (1 - B1) = 1 + B1 / (1 - B1) := by
      field_simp [hne1]
      ring
    have hinv' : 1 / x ^ 2 ≤ 1 + B1 / (1 - B1) := by
      rwa [← hrec]
    -- Keep the endpoint identity separate so the two linear moments have the same integrand.
    linarith [horigin, hkey, hinv', hfirst, hlast, hax_eq]
  -- Divide the resulting bound by `2α`.
  have h2α : (0 : ℝ) < 2 * α := by linarith
  have hne : (1 : ℝ) - B1 ≠ 0 := (sub_pos.mpr hB1lt).ne'
  have h1 : 2 * α * (B1 / (2 * α * (1 - B1))) = B1 / (1 - B1) := by
    field_simp [hα0.ne', hne]
  have h2 : 2 * α * (B1 / (4 * α)) = B1 / 2 := by
    field_simp
    ring
  have h3 : 2 * α * (1 / (2 * M n)) = α / M n := by
    field_simp
  have h4 : 2 * α * (B1 / (4 * α * M n)) = B1 / (2 * M n) := by
    field_simp
    ring
  have h5 : 2 * α * ((a ^ 2) ^ 2 * (n : ℝ) * M n * ((n : ℝ) - 2) * B1 / (4 * α) * I3)
      = (a ^ 2) ^ 2 * (n : ℝ) * M n * ((n : ℝ) - 2) * B1 / 2 * I3 := by
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ h2α
  rw [mul_one, mul_add, mul_add, mul_add, mul_add, h1, h2, h3, h4, h5]
  exact hmain

end Sendov.Classical
