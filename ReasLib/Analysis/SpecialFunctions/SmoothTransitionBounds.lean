/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the exponential cutoff and its transition denominator -/

public section

open scoped ContDiff

theorem Real.pow_mul_exp_neg_le_factorial {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    y ^ k * Real.exp (-y) ≤ k.factorial := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa [mul_comm] using (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp y hy k)

namespace expNegInvGlue

/-- An inverse-power monomial weighted by the smooth cutoff at zero. -/
noncomputable abbrev invPowMul (k : ℕ) (x : ℝ) := x⁻¹ ^ k * expNegInvGlue x

theorem contDiff_invPowMul (k : ℕ) : ContDiff ℝ ∞ (invPowMul k) := by
  simpa only [invPowMul, Polynomial.eval_pow, Polynomial.eval_X] using
    (contDiff_polynomial_eval_inv_mul (n := ⊤) (Polynomial.X ^ k))

theorem hasDerivAt_invPowMul (k : ℕ) (x : ℝ) :
    HasDerivAt (invPowMul k) (invPowMul (k + 2) x - k * invPowMul (k + 1) x) x := by
  have h := hasDerivAt_polynomial_eval_inv_mul ((Polynomial.X : Polynomial ℝ) ^ k) x
  simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
  convert! h using 1
  cases k <;> simp [invPowMul, pow_add]
  ring

theorem abs_invPowMul_le (k : ℕ) (x : ℝ) : |invPowMul k x| ≤ k.factorial := by
  by_cases hx : x ≤ 0
  · simp [invPowMul, zero_of_nonpos hx]
  · simpa [invPowMul, expNegInvGlue, hx, abs_of_nonneg (le_of_not_ge hx)] using
      Real.pow_mul_exp_neg_le_factorial (inv_nonneg.mpr (le_of_not_ge hx)) k

theorem half_le_denom (x : ℝ) :
    expNegInvGlue (1 / 2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  rcases le_total (1 / 2 : ℝ) x with hx | hx
  · exact (expNegInvGlue.monotone hx).trans (le_add_of_nonneg_right (nonneg _))
  · exact (expNegInvGlue.monotone (by linarith : (1 / 2 : ℝ) ≤ 1 - x)).trans (le_add_of_nonneg_left (nonneg _))

theorem one_div_nine_le_denom (x : ℝ) :
    (1 / 9 : ℝ) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  apply le_trans _ (half_le_denom x)
  norm_num only [expNegInvGlue, show ¬((1 : ℝ) / 2 ≤ 0) by norm_num, ↓reduceIte, inv_div, inv_one]
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

theorem abs_inv_denom_le (x : ℝ) :
    |(expNegInvGlue x + expNegInvGlue (1 - x))⁻¹| ≤ 9 := by
  have hp := Real.smoothTransition.pos_denom x
  rw [abs_of_nonneg (by positivity)]
  exact (inv_le_comm₀ hp (by norm_num)).mpr (by simpa using one_div_nine_le_denom x)

theorem abs_inv_denom_pow_le (k : ℕ) (x : ℝ) :
    |(expNegInvGlue x + expNegInvGlue (1 - x))⁻¹ ^ k| ≤ (9 : ℝ) ^ k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_inv_denom_le x) k

end expNegInvGlue
