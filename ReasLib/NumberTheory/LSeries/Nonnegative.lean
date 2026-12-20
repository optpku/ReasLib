/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Bounds for Dirichlet series with nonnegative coefficients
-/

public section

open Complex
open scoped ComplexOrder

variable {a : ℕ → ℂ} {σ : ℝ} {s : ℂ}

theorem LSeries.norm_eq_tsum_norm_of_nonneg (ha : ∀ n, 0 ≤ a n)
    (hσ : LSeriesSummable a (σ : ℂ)) :
    ‖LSeries a σ‖ = ∑' n, ‖LSeries.term a σ n‖ := by
  have hn (n : ℕ) : 0 ≤ LSeries.term a σ n := LSeries.term_nonneg (ha n) σ
  unfold LSeries
  rw [← re_eq_norm.mpr (tsum_nonneg hn), re_tsum hσ]
  exact tsum_congr fun n ↦ re_eq_norm.mpr (hn n)

/-- In the half-plane of absolute convergence, a Dirichlet series with
nonnegative coefficients is bounded by its value at the real boundary point. -/
theorem LSeries.norm_le_of_nonneg (ha : ∀ n, 0 ≤ a n)
    (hσ : LSeriesSummable a (σ : ℂ)) (hs : σ ≤ s.re) :
    ‖LSeries a s‖ ≤ ‖LSeries a σ‖ := by
  have hsum : Summable (LSeries.term a s) := hσ.of_re_le_re hs
  rw [norm_eq_tsum_norm_of_nonneg ha hσ]
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_mono hσ.norm (norm_term_le_of_re_le_re _ hs))

/-- Strict comparison needs just one nonzero coefficient past the first. -/
theorem LSeries.norm_lt_of_nonneg (ha : ∀ n, 0 ≤ a n)
    (hσ : LSeriesSummable a (σ : ℂ)) (hs : σ < s.re)
    {n : ℕ} (hn : 1 < n) (han : a n ≠ 0) :
    ‖LSeries a s‖ < ‖LSeries a σ‖ := by
  have hsum : Summable (LSeries.term a s) := hσ.of_re_le_re hs.le
  rw [norm_eq_tsum_norm_of_nonneg ha hσ]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans_lt (hsum.norm.tsum_strict_mono hσ.norm
    (Pi.lt_def.mpr ⟨norm_term_le_of_re_le_re _ hs.le, n, ?_⟩))
  have hn₀ := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  simp only [norm_term_eq, hn₀, ↓reduceIte, ofReal_re]
  exact div_lt_div_of_pos_left (norm_pos_iff.mpr han) (by positivity)
    (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn) hs)

/-- On every closed right half-plane strictly to the right of `1`, the
maximum norm of the zeta function is attained at its leftmost real point. -/
theorem norm_riemannZeta_le_of_le_re (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖riemannZeta s‖ ≤ ‖riemannZeta σ‖ := by
  have hσ' : 1 < (σ : ℂ).re := hσ
  rw [← LSeries_one_eq_riemannZeta (hσ.trans_le hs), ← LSeries_one_eq_riemannZeta hσ']
  exact LSeries.norm_le_of_nonneg (fun _ ↦ zero_le_one) (LSeriesSummable_one_iff.mpr hσ') hs

/-- The bound is strict in the open half-plane. -/
theorem norm_riemannZeta_lt_of_lt_re (hσ : 1 < σ) (hs : σ < s.re) :
    ‖riemannZeta s‖ < ‖riemannZeta σ‖ := by
  have hσ' : 1 < (σ : ℂ).re := hσ
  rw [← LSeries_one_eq_riemannZeta (hσ.trans hs), ← LSeries_one_eq_riemannZeta hσ']
  exact LSeries.norm_lt_of_nonneg (fun _ ↦ zero_le_one)
    (LSeriesSummable_one_iff.mpr hσ') hs (n := 2) one_lt_two one_ne_zero

namespace LSeries

private lemma re_div_cpow {n : ℕ} (hn : n ≠ 0) (a σ t : ℝ) :
    ((a : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      a * Real.exp (-(Real.log n * σ)) * Real.cos (t * Real.log n) := by
  rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn)]
  simp only [← natCast_log, mul_re, mul_im, neg_re, neg_im, add_re, add_im, ofReal_re,
    ofReal_im, I_re, I_im, zero_mul, mul_zero, zero_add, add_zero, one_mul, sub_zero,
    sub_self, exp_re, mul_neg, Real.cos_neg]
  rw [mul_comm t, mul_assoc]

/-- The trigonometric polynomial `3 + 4 cos θ + cos (2θ)` is nonnegative.
Here it acts on the values of any Dirichlet series with nonnegative real
coefficients at three equally spaced heights. -/
theorem three_four_one_nonneg {a : ℕ → ℝ} {σ t : ℝ} {x y z : ℂ}
    (ha : ∀ n, 0 ≤ a n) (ha₀ : a 0 = 0)
    (h₀ : HasSum (fun n : ℕ ↦ (a n : ℂ) / (n : ℂ) ^ (σ : ℂ)) x)
    (h₁ : HasSum (fun n : ℕ ↦ (a n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)) y)
    (h₂ : HasSum (fun n : ℕ ↦ (a n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)) z) :
    0 ≤ 3 * x.re + 4 * y.re + z.re := by
  have h := (((hasSum_re h₀).mul_left 3).add ((hasSum_re h₁).mul_left 4)).add (hasSum_re h₂)
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · simp [hn, ha₀]
  have hz := re_div_cpow hn (a n) σ 0
  simp only [ofReal_zero, mul_zero, add_zero, zero_mul, Real.cos_zero, mul_one] at hz
  rw [hz, re_div_cpow hn, show 2 * I * (t : ℂ) = I * ((2 * t : ℝ) : ℂ) by push_cast; ring,
    re_div_cpow hn, mul_assoc 2 t, Real.cos_two_mul]
  convert mul_nonneg (mul_nonneg (ha n) (Real.exp_pos (-(Real.log n * σ))).le)
    (mul_nonneg zero_le_two (sq_nonneg (1 + Real.cos (t * Real.log n)))) using 1
  ring

end LSeries
