/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds for the exponential cutoff

The functions `x ↦ x⁻ᵐ * expNegInvGlue x` are smooth even at zero and closed
under differentiation up to finite linear combinations. Factorial bounds
give explicit Lipschitz constants. The same basis describes the derivative
of the reciprocal powers used to normalize the smooth transition.
-/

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

@[simp] theorem invPowMul_zero : invPowMul 0 = expNegInvGlue := by
  funext x
  simp [invPowMul]

theorem invPowMul_eq_zero_of_nonpos {m : ℕ} {x : ℝ} (hx : x ≤ 0) : invPowMul m x = 0 := by
  simp [invPowMul, expNegInvGlue.zero_of_nonpos hx]

theorem invPowMul_nonneg (m : ℕ) (x : ℝ) : 0 ≤ invPowMul m x := by
  by_cases hx : x ≤ 0
  · rw [invPowMul_eq_zero_of_nonpos hx]
  · unfold invPowMul
    have : 0 ≤ x⁻¹ := inv_nonneg.mpr (le_of_not_ge hx)
    exact mul_nonneg (pow_nonneg this _) (expNegInvGlue.nonneg x)

theorem abs_invPowMul_le_mul_pow (m k : ℕ) (x : ℝ) :
    |invPowMul m x| ≤ ((m + k).factorial : ℝ) * |x| ^ k := by
  have he : invPowMul m x = invPowMul (m + k) x * x ^ k := by
    by_cases hx : x = 0
    · subst x
      simp [invPowMul, expNegInvGlue.zero_of_nonpos]
    · rw [invPowMul, invPowMul, pow_add, inv_pow, inv_pow]
      field_simp
  rw [he, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (abs_invPowMul_le _ _) (by positivity)

/-- A single coefficient estimate controls a flat polynomial on the entire
line and its vanishing to any prescribed order at zero. -/
theorem abs_eval₂_inv_mul_le {R : Type*} [Semiring R] (p : Polynomial R) (σ : R →+* ℝ)
    (k : ℕ) (x : ℝ) :
    |p.eval₂ σ x⁻¹ * expNegInvGlue x| ≤
      (∑ j ∈ p.support, |σ (p.coeff j)| * ((j + k).factorial : ℝ)) * |x| ^ k := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_invPowMul_le_mul_pow j k x) (abs_nonneg _)

/-- A computable Lipschitz constant for the monomial of degree `m`. -/
def invPowMulLipschitzBound (m : ℕ) : ℕ := (m + 2).factorial + m * (m + 1).factorial

theorem lipschitzWith_invPowMul (m : ℕ) :
    LipschitzWith (invPowMulLipschitzBound m) (invPowMul m) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((contDiff_invPowMul m).differentiable (by simp))
  intro x
  rw [(hasDerivAt_invPowMul m x).deriv]
  apply NNReal.coe_le_coe.mp
  have h : |invPowMul (m + 2) x - (m : ℝ) * invPowMul (m + 1) x| ≤
      (m + 2).factorial + (m : ℝ) * (m + 1).factorial := by
    apply (abs_sub _ _).trans
    refine add_le_add (abs_invPowMul_le _ _) ?_
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_invPowMul_le _ _) (Nat.cast_nonneg _)
  simpa [Real.norm_eq_abs, invPowMulLipschitzBound] using h

theorem hasDerivAt (x : ℝ) : HasDerivAt expNegInvGlue (invPowMul 2 x) x := by
  simpa using hasDerivAt_invPowMul 0 x

/-- The normalization denominator of `Real.smoothTransition`. -/
noncomputable abbrev denom (x : ℝ) := expNegInvGlue x + expNegInvGlue (1 - x)

noncomputable abbrev invDenomPow (k : ℕ) (x : ℝ) := (denom x)⁻¹ ^ k

theorem contDiff_denom : ContDiff ℝ ∞ denom :=
  expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem hasDerivAt_denom (x : ℝ) :
    HasDerivAt denom (invPowMul 2 x - invPowMul 2 (1 - x)) x := by
  convert! (expNegInvGlue.hasDerivAt x).add
    ((expNegInvGlue.hasDerivAt (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)) using 1
  simp [sub_eq_add_neg]

theorem contDiff_inv_denom : ContDiff ℝ ∞ denom⁻¹ :=
  contDiff_denom.inv (fun x => (Real.smoothTransition.pos_denom x).ne')

theorem hasDerivAt_inv_denom (x : ℝ) :
    HasDerivAt denom⁻¹
      (-(denom x)⁻¹ ^ 2 * (invPowMul 2 x - invPowMul 2 (1 - x))) x := by
  refine ((hasDerivAt_denom x).inv (Real.smoothTransition.pos_denom x).ne').congr_deriv ?_
  rw [div_eq_mul_inv, ← inv_pow]
  ring

theorem contDiff_invDenomPow (k : ℕ) : ContDiff ℝ ∞ (invDenomPow k) := contDiff_inv_denom.pow k

theorem hasDerivAt_invDenomPow (k : ℕ) (x : ℝ) :
    HasDerivAt (invDenomPow k)
      (-(k : ℝ) * (invPowMul 2 x - invPowMul 2 (1 - x)) * invDenomPow (k + 1) x) x := by
  have h := (hasDerivAt_inv_denom x).pow k
  refine h.congr_deriv ?_
  dsimp [invDenomPow]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    ring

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
