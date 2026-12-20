/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurentChebyshev
public import ReasLib.Algebra.Polynomial.ChebyshevCache
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

/-!
# Evaluating a paired Laurent expression with a Chebyshev cache

For paired Laurent coefficients with common denominator `D`, this module relates
the associated real polynomial to an integer linear combination of first-kind
Chebyshev polynomials. The weight at each positive degree is the sum of the integer
numerators at the two opposite exponents. The degree-zero weight accounts for
subtracting the rational constant `κ`.

When the coefficient cache is valid up to the largest paired exponent, evaluating
the integer coefficient list from the cache and dividing by `D` gives the value
of the real polynomial minus `κ`.
-/

public section

namespace Polynomial.Chebyshev

open scoped BigOperators
open ADMM.UnitCircle.LowerCertificate

/-- For a first-kind Chebyshev cache valid through `N` and `n ≤ N`, evaluating the
real polynomial of the paired Laurent coefficients scaled by `1 / D` and
subtracting `κ` gives the evaluation of the integer cache transform divided by
`D`. The scaled zero weight is `c₀ / D - κ`, and each successor weight is the
sum of its two paired integer coefficients. -/
theorem eval_realPolynomial_pairedLaurent_sub_eq (T : ℕ → List ℤ) (N : ℕ)
    (hT : ChebyshevCacheValid T N) (n : ℕ) (hn : n ≤ N)
    (c₀ D : ℤ) (cp cm : Fin n → ℤ) (g : Fin (n + 1) → ℤ) (κ : ℚ)
    (hzero : (g 0 : ℚ) / D = (c₀ : ℚ) / D - κ)
    (hpair : ∀ i : Fin n, g i.succ = cp i + cm i) (x : ℝ) :
    (realPolynomial (pairedLaurent n ((c₀ : ℚ) / D)
      (fun i ↦ (cp i : ℚ) / D) (fun i ↦ (cm i : ℚ) / D))).eval x - κ =
      Polynomial.Rat.evaluate (Polynomial.Int.toRational
        (IntegerCoefficients.chebyshevTransform T n g)) x / D := by
  rw [realPolynomial_pairedLaurent, IntegerCoefficients.evaluate_chebyshevTransform
    T N hT n hn, Fin.sum_univ_succ]
  simp only [eval_add, eval_C, eval_finsetSum, eval_mul, Fin.val_zero,
    _root_.Int.natCast_zero, T_zero, eval_one, mul_one, Fin.val_succ,
    _root_.Int.natCast_add, _root_.Int.natCast_one]
  rw [add_div, Finset.sum_div]
  have hz : (g 0 : ℝ) / D = (c₀ : ℝ) / D - κ := by
    simpa only [_root_.Rat.cast_div, _root_.Rat.cast_sub, _root_.Rat.cast_intCast]
      using congrArg (fun q : ℚ ↦ (q : ℝ)) hzero
  rw [hz]
  have hs : (∑ i : Fin n,
      ((((cp i : ℚ) / D + (cm i : ℚ) / D : ℚ) : ℝ) *
        (Polynomial.Chebyshev.T ℝ (i.val + 1 : ℤ)).eval x)) =
      ∑ i : Fin n, (g i.succ : ℝ) * (Polynomial.Chebyshev.T ℝ (i.val + 1 : ℤ)).eval x / D := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hpair i]
    simp only [_root_.Rat.cast_add, _root_.Rat.cast_div, _root_.Rat.cast_intCast,
      _root_.Int.cast_add]
    simp only [div_eq_mul_inv]
    ring
  rw [hs]
  simp only [_root_.Rat.cast_div, _root_.Rat.cast_intCast]
  ring

end Polynomial.Chebyshev
