/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/FlatBounds.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib
import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Glue

namespace OAI

noncomputable section
namespace BalancedTransport.Effectivity
open Polynomial

def rhoPolynomial : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => X ^ 2 * (rhoPolynomial n - (rhoPolynomial n).derivative)

def rhoWeight (p : Polynomial ℤ) (k : ℕ) : ℕ :=
  ∑ j ∈ p.support, (p.coeff j).natAbs * (j + k).factorial

def rhoJet (n : ℕ) (x : ℝ) : ℝ :=
  (rhoPolynomial n).eval₂ (Int.castRingHom ℝ) x⁻¹ * expNegInvGlue x

lemma rhoJet_zero (x : ℝ) : rhoJet 0 x = expNegInvGlue x := by
  simp [rhoJet, rhoPolynomial]

lemma rhoJet_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (rhoJet n) (rhoJet (n + 1) x) x := by
  unfold rhoJet
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul
    ((rhoPolynomial n).map (Int.castRingHom ℝ)) x
  simpa [rhoJet, rhoPolynomial, ← Polynomial.eval₂_eq_eval_map,
    Polynomial.derivative_map] using h

lemma rhoJet_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (rhoJet n) := by
  unfold rhoJet
  simpa only [← Polynomial.eval₂_eq_eval_map] using
    (expNegInvGlue.contDiff_polynomial_eval_inv_mul
      ((rhoPolynomial n).map (Int.castRingHom ℝ)) (n := (⊤ : ℕ∞)))

lemma rhoJet_eq_iteratedDeriv (n : ℕ) : rhoJet n = iteratedDeriv n expNegInvGlue := by
  induction n with
  | zero => exact funext rhoJet_zero
  | succ n ih =>
    rw [iteratedDeriv_succ, ← ih]
    exact funext (fun x => (rhoJet_hasDerivAt n x).deriv.symm)

lemma rhoJet_zero_of_nonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) : rhoJet n x = 0 := by
  simp [rhoJet, expNegInvGlue.zero_of_nonpos hx]

lemma rhoJet_bound (n : ℕ) (x : ℝ) : |rhoJet n x| ≤ (rhoWeight (rhoPolynomial n) 0 : ℝ) := by
  simpa [rhoJet, rhoWeight] using
    expNegInvGlue.abs_eval₂_inv_mul_le (rhoPolynomial n) (Int.castRingHom ℝ) 0 x

lemma rhoJet_seam_bound (n k : ℕ) {x ε : ℝ} (hε : 0 ≤ ε) (hx : x ≤ ε) :
    |rhoJet n x| ≤ (rhoWeight (rhoPolynomial n) k : ℝ) * ε ^ k := by
  by_cases hxpos : 0 < x
  · have h : |rhoJet n x| ≤ (rhoWeight (rhoPolynomial n) k : ℝ) * x ^ k := by
      simpa [rhoJet, rhoWeight, abs_of_pos hxpos] using
        expNegInvGlue.abs_eval₂_inv_mul_le (rhoPolynomial n) (Int.castRingHom ℝ) k x
    exact h.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxpos.le hx _) (Nat.cast_nonneg _))
  · rw [rhoJet_zero_of_nonpos n (le_of_not_gt hxpos), abs_zero]
    positivity

end BalancedTransport.Effectivity
end

end OAI
