/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Chengliang Tan, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Roots of iterated polynomial derivatives

Iterated differentiation over an additively torsion-free semiring lowers the
natural degree by the order of differentiation, truncated at zero.
The last nonconstant derivative of a split polynomial over a field of characteristic zero
has a single root at the mean of the original roots counted with multiplicity.
-/

public section

namespace Polynomial

/-- Over an additively torsion-free semiring, the natural degree of the `k`-fold
derivative is the original natural degree minus `k`, with subtraction truncated at zero. -/
theorem natDegree_iterate_derivative_eq {R : Type*} [Semiring R] [IsAddTorsionFree R]
    (p : R[X]) (k : ℕ) : (derivative^[k] p).natDegree = p.natDegree - k := by
  letI : HasUniqueDiv R := ⟨by
    intro n hn a b hab
    exact eq_of_nsmul_eq_nsmul_of_addCommute hn (add_comm a b) hab⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

/-- For a split polynomial of degree `s + 1` over a field of characteristic zero, the
`s`-fold derivative has a single root, the mean of the roots counted with multiplicity. -/
theorem Splits.rootSet_iterate_derivative_eq_singleton_mean {K : Type*} [Field K] [CharZero K]
    {p : K[X]} {s : ℕ} (hp : p.Splits) (hdegree : p.natDegree = s + 1) :
    (derivative^[s] p).rootSet K = {p.roots.sum / ((s : K) + 1)} := by
  -- Only the two highest coefficients survive, and Vieta identifies their ratio.
  have hpos : 0 < p.natDegree := by omega
  have hne : p ≠ 0 := ne_zero_of_natDegree_gt hpos
  have hnext : p.coeff s = -p.leadingCoeff * p.roots.sum := by
    have h := hp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    simpa only [nextCoeff_of_natDegree_pos hpos, hdegree, Nat.add_sub_cancel] using h
  have hfactorial : (s + 1).descFactorial s = (s + 1) * s.factorial := by
    simpa [Nat.descFactorial_self] using Nat.succ_descFactorial s s
  have hsmall : (derivative^[s] p).natDegree ≤ 1 := by
    simpa only [hdegree, Nat.add_sub_cancel_left] using natDegree_iterate_derivative p s
  have hlead : p.coeff (s + 1) = p.leadingCoeff := by
    rw [← hdegree, coeff_natDegree]
  have haffine : derivative^[s] p =
      C ((s.factorial : K) * p.leadingCoeff) *
        (C ((s : K) + 1) * X + C (-p.roots.sum)) := by
    rw [eq_X_add_C_of_natDegree_le_one hsmall, coeff_iterate_derivative,
      coeff_iterate_derivative]
    simp only [Nat.add_comm 1 s, Nat.zero_add, hfactorial, Nat.descFactorial_self,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hnext,
      hlead, C_mul, C_neg, C_add, C_1]
    ring
  have hfac : (s.factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero s
  have hslope : (s : K) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero s
  classical
  let slope : Kˣ := Units.mk0 ((s : K) + 1) hslope
  rw [haffine, rootSet_def, aroots_def, Algebra.algebraMap_self, Polynomial.map_id,
    roots_C_mul _ (mul_ne_zero hfac (leadingCoeff_ne_zero.mpr hne))]
  change ((C (slope : K) * X + C (-p.roots.sum)).roots.toFinset : Set K) = _
  rw [roots_C_mul_X_add_C_of_IsUnit, Multiset.toFinset_singleton, Finset.coe_singleton]
  simp only [Units.val_inv_eq_inv_val, slope, Units.val_mk0, mul_neg, neg_neg,
    div_eq_mul_inv, mul_comm]

end Polynomial
