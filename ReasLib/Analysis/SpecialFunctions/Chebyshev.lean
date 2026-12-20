/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-!
# Chebyshev polynomials and the unit circle

The second-kind polynomial `U_n` factors over the cosine roots
`cos (π k / (n + 1))` for `1 ≤ k ≤ n`, with leading coefficient `2^n`.
For `|y| < 1` its value is `sin ((n + 1) arccos y) / √(1 - y²)`.

For a unit complex number `z`, the real part of `z^k` is `T_k(z.re)` and
the imaginary part is `z.im * U_(k - 1)(z.re)`, for every integer `k`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open scoped BigOperators

namespace Polynomial.Chebyshev

/-- Reindexing `k = j + 1` turns the range product into the interval
product `∏_{k = 1}^n`. -/
private lemma prod_range_succ_eq_prod_Icc {α : Type*} [CommMonoid α] (n : ℕ) (f : ℕ → α) :
    Finset.prod (Finset.range n) (fun k ↦ f (k + 1)) = ∏ k ∈ Finset.Icc 1 n, f k := by
  have hinterval : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  simpa [hinterval, Nat.add_comm] using (Finset.prod_Ico_eq_prod_range f 1 (n + 1)).symm

/-- Evaluating the real Chebyshev polynomial of the second kind `U_n` gives `2^n` times
the product of the linear factors for the cosine roots indexed by `1, ..., n`. -/
lemma eval_U_real_eq_prod_Icc (n : ℕ) (y : ℝ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y =
      ((2 : ℝ) ^ n * (∏ k ∈ Finset.Icc 1 n, (y - Real.cos (Real.pi * k / (n + 1))))) := by
  classical
  let root (k : ℕ) : ℝ := Real.cos ((k + 1) * Real.pi / (n + 1))
  have hinj : Set.InjOn root (Finset.range n) :=
    (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  have hroots : Multiset.card (U ℝ n).roots = (U ℝ n).natDegree := by
    rw [roots_U_real, natDegree_U_natCast]
    change ((Finset.range n).image root).card = n
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hEval := congrArg (fun p : Polynomial ℝ ↦ p.eval y) hprod
  have hRangeImage :
      (U ℝ n).eval y = (2 : ℝ) ^ n * ∏ z ∈ (Finset.range n).image root, (y - z) := by
    simpa only [roots_U_real, leadingCoeff_U_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
      Polynomial.eval_X, Finset.prod, root] using hEval.symm
  rw [hRangeImage, Finset.prod_image hinj]
  congr 1
  simpa only [root, Nat.cast_add, Nat.cast_one, mul_comm (Real.pi)] using
    (prod_range_succ_eq_prod_Icc n (fun k ↦ y - Real.cos (Real.pi * k / (n + 1))))

/-- For `|y| < 1`, the real Chebyshev polynomial of the second kind `U_n` evaluates to
`sin ((n + 1) arccos y) / √(1 - y²)`. -/
lemma eval_U_real_eq_sin_arccos {y : ℝ} (hy : |y| < 1) (n : ℕ) :
    (U ℝ (n : ℤ)).eval y =
      Real.sin ((n + 1 : ℝ) * Real.arccos y) / Real.sqrt (1 - y ^ (2 : ℕ)) := by
  obtain ⟨hyl, hyr⟩ := abs_lt.mp hy
  have hsqrtne : Real.sqrt (1 - y ^ (2 : ℕ)) ≠ 0 := by
    apply Real.sqrt_ne_zero'.2
    nlinarith [mul_pos (sub_pos.mpr hyr) (show 0 < 1 + y by linarith)]
  exact (eq_div_iff hsqrtne).2 <| by
    simpa only [Real.cos_arccos hyl.le hyr.le, Real.sin_arccos, Int.cast_add, Int.cast_natCast,
      Int.cast_one] using U_real_cos (Real.arccos y) (n : ℤ)

end Polynomial.Chebyshev

namespace Complex

/-- For a norm-one complex number, the real coordinate of its integer power `z ^ k`
is the first-kind Chebyshev polynomial `T_k` evaluated at `z.re`. -/
theorem zpow_re_eq_chebyshev_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    (z ^ k).re = (Polynomial.Chebyshev.T ℝ k).eval z.re := by
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff z).mp hz
  rw [← exp_int_mul, ← mul_assoc, ← ofReal_intCast, ← ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Polynomial.Chebyshev.T_real_cos]

/-- For a norm-one complex number, the imaginary coordinate of its integer power `z ^ k`
is `z.im` times the second-kind Chebyshev polynomial `U_{k-1}` evaluated at `z.re`. -/
theorem zpow_im_eq_mul_chebyshev_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    (z ^ k).im = z.im * (Polynomial.Chebyshev.U ℝ (k - 1)).eval z.re := by
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff z).mp hz
  rw [← exp_int_mul, ← mul_assoc, ← ofReal_intCast, ← ofReal_mul,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, mul_comm (Real.sin θ)]
  simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using
    (Polynomial.Chebyshev.U_real_cos θ (k - 1)).symm

end Complex
