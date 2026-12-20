/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/AlternatingFlow/Quantitative.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Glue
public import ReasLib.Analysis.Calculus.IteratedDeriv.Reciprocal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit higher derivative estimates for the smooth transition

The derivative of `invPowMul m` involves only the next two degrees. Bounding
each branch by the factorial for the larger degree costs a factor of at most
two per differentiation. The resulting integer bounds are suitable for
computable approximations.
-/

public section

open scoped ContDiff

namespace expNegInvGlue

theorem abs_iteratedDeriv_invPowMul_le (r m : ℕ) (x : ℝ) :
    |iteratedDeriv r (invPowMul m) x| ≤ (2 : ℝ) ^ r * (m + 2 * r).factorial := by
  induction r generalizing m with
  | zero => simpa using abs_invPowMul_le m x
  | succ r ih =>
    rw [iteratedDeriv_succ', show deriv (invPowMul m) = _ from
      funext fun x => (hasDerivAt_invPowMul m x).deriv]
    have hs (j : ℕ) : ContDiffAt ℝ (r : ℕ∞ω) (invPowMul j) x :=
      ((contDiff_invPowMul j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    change |iteratedDeriv r (invPowMul (m + 2) - fun x => (m : ℝ) * invPowMul (m + 1) x) x| ≤ _
    rw [iteratedDeriv_sub (hs _) (contDiffAt_const.mul (hs _)), iteratedDeriv_const_mul _ (hs _)]
    have hi := ih (m + 2)
    rw [show m + 2 + 2 * r = m + 2 * (r + 1) by omega] at hi
    have hj : |(m : ℝ) * iteratedDeriv r (invPowMul (m + 1)) x| ≤
        2 ^ r * ((m + 2 * (r + 1)).factorial : ℝ) := by
      rw [abs_mul, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left (ih _) (Nat.cast_nonneg m)).trans
      rw [show m + 2 * (r + 1) = (m + 1 + 2 * r) + 1 by omega, Nat.factorial_succ,
        Nat.cast_mul, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ m + 1 + 2 * r + 1))
        (by positivity)
    refine (abs_sub _ _).trans ((add_le_add hi hj).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- A uniform integer upper bound on the norm of the order-`r` derivative. -/
def derivBound (r : ℕ) : ℕ := 2 ^ r * (2 * r).factorial

theorem norm_iteratedFDeriv_le (r : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ r expNegInvGlue x‖ ≤ derivBound r := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, derivBound] using
    abs_iteratedDeriv_invPowMul_le r 0 x

lemma norm_iteratedFDeriv_denom_le (r : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ r denom x‖ ≤ (2 * derivBound r : ℕ) := by
  have hs : ContDiff ℝ ∞ (fun x => expNegInvGlue (1 - x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  unfold denom
  rw [fun_iteratedFDeriv_add_apply (expNegInvGlue.contDiff (n := ⊤) |>.of_le
    (WithTop.coe_le_coe.mpr le_top : (r : ℕ∞ω) ≤ ∞) |>.contDiffAt)
      (hs.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt)]
  apply (norm_add_le _ _).trans
  have h₂ : ‖iteratedFDeriv ℝ r (fun x => expNegInvGlue (1 - x)) x‖ ≤ derivBound r := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_sub]
    simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using norm_iteratedFDeriv_le r (1 - x)
  have h₁ := norm_iteratedFDeriv_le r x
  push_cast
  linarith

def invDenomDerivBound (r : ℕ) : ℕ := Real.reciprocalDerivBound 9 (fun i => 2 * derivBound i) r

lemma norm_iteratedFDeriv_inv_denom_le (r : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ r (fun x => (denom x)⁻¹) x‖ ≤ invDenomDerivBound r := by
  apply Real.norm_iteratedFDeriv_inv_comp_le denom contDiff_denom
    (fun i => 2 * derivBound i) norm_iteratedFDeriv_denom_le 9 (by norm_num)
    (fun x => Real.smoothTransition.pos_denom x) _ r x
  intro x
  exact (le_abs_self _).trans (abs_inv_denom_le x)

end expNegInvGlue

namespace Real.smoothTransition

open expNegInvGlue

def derivBound (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), r.choose i * expNegInvGlue.derivBound i * invDenomDerivBound (r - i)

lemma norm_iteratedFDeriv_le (r : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ r Real.smoothTransition x‖ ≤ derivBound r := by
  have he : Real.smoothTransition = fun x => expNegInvGlue x * (denom x)⁻¹ := by
    funext x; simp only [Real.smoothTransition, denom, div_eq_mul_inv]
  rw [he]
  apply (norm_iteratedFDeriv_mul_le (expNegInvGlue.contDiff (n := ⊤))
    (contDiff_denom.inv (fun x => (Real.smoothTransition.pos_denom x).ne')) x
    (WithTop.coe_le_coe.mpr le_top : (r : ℕ∞ω) ≤ ∞)).trans
  simp only [derivBound, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul _ (norm_iteratedFDeriv_inv_denom_le (r - i) x) (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (expNegInvGlue.norm_iteratedFDeriv_le i x) (Nat.cast_nonneg _)

end Real.smoothTransition
