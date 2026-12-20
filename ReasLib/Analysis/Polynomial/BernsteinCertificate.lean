/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatCoefficients
public import ReasLib.Analysis.Polynomial.Bernstein
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Rational Bernstein certificates for polynomial positivity

This module computes exact rational power coefficients of Bernstein basis
polynomials and their linear combinations. The ordinary and fast
coefficient formulas agree with Bernstein evaluation on the unit interval.

For a rational polynomial on `[a, b]`, equality of the affine pullback's
coefficients with a Bernstein expansion certifies positivity when all
Bernstein weights have a common positive lower bound. This uses the
nonnegative Bernstein basis and its partition of unity. The certificate
also supports direct computation of the affine pullback coefficients.
-/

@[expose] public section

namespace Polynomial.Rat

open scoped BigOperators

/-- Exact power coefficients of one Bernstein basis polynomial. -/
def basis (n k : ℕ) : Coefficients :=
  scale (Nat.fast_choose n k : ℚ) (multiply (power [0, 1] k) (power [1, -1] (n - k)))

/-- On the closed unit interval, the exact rational list evaluates to the Bernstein basis function. -/
theorem evaluate_basis (n k : ℕ) (x : unitInterval) :
    evaluate (basis n k) x = bernstein n k x := by
  simp [basis, ← Nat.choose_eq_fast_choose, evaluate_scale, evaluate_multiply,
    evaluate_power, bernstein_apply,
    sub_eq_add_neg, mul_assoc]

/-- Bernstein expansion over rationals, kept in a computational representation. -/
def expansion (n : ℕ) (c : Fin (n + 1) → ℚ) : Coefficients :=
  sum (List.ofFn (fun k : Fin (n + 1) ↦ scale (c k) (basis n k)))

/-- On the closed unit interval, the rational expansion evaluates to the weighted sum of
Bernstein basis functions, with its coefficients cast to reals. -/
theorem evaluate_expansion (n : ℕ) (c : Fin (n + 1) → ℚ) (x : unitInterval) :
    evaluate (expansion n c) x =
      ∑ k : Fin (n + 1), (c k : ℝ) * bernstein n k x := by
  unfold expansion
  rw [evaluate_sum, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  change evaluate (scale (c k) (basis n k)) (x : ℝ) = _
  rw [evaluate_scale, evaluate_basis]

/-- Exact equality of the affine pullback coefficient list with a Bernstein expansion
whose coefficients have a positive common lower bound certifies strict positivity on
the entire closed interval with endpoints `a < b`. -/
theorem eval_pos_on_Icc_of_bernstein (p : Coefficients) (a b : ℚ) (hab : a < b)
    (n : ℕ) (c : Fin (n + 1) → ℚ) (δ : ℚ) (hδ : 0 < δ)
    (hc : ∀ k, δ ≤ c k)
    (heq : compose p [a, b - a] = expansion n c)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) : 0 < evaluate p x := by
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr (_root_.Rat.cast_lt.mpr hab)
  let t : unitInterval := ⟨(x - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hba.le
    · exact (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have ht : evaluate [a, b - a] (t : ℝ) = x := by
    simp only [evaluate_cons, evaluate_nil, mul_zero, add_zero, _root_.Rat.cast_sub]
    dsimp [t]
    rw [mul_comm ((x - a) / (b - a)), mul_div_cancel₀ _ (ne_of_gt hba)]
    ring
  have hExpansion :
      evaluate (expansion n c) t =
        (Polynomial.bernsteinExpansion n (fun k ↦ (c k : ℝ))).eval (t : ℝ) := by
    rw [evaluate_expansion, Polynomial.eval_bernsteinExpansion]
  have hs : (δ : ℝ) ≤ evaluate (expansion n c) t := by
    rw [hExpansion]
    exact Polynomial.le_eval_bernsteinExpansion n (fun k ↦ (c k : ℝ)) (δ : ℝ)
      (fun k ↦ _root_.Rat.cast_le.mpr (hc k)) t
  have h := congrArg (fun q ↦ evaluate q (t : ℝ)) heq
  rw [evaluate_compose, ht] at h
  rw [h]
  exact (_root_.Rat.cast_pos.mpr hδ).trans_le hs

/-- Ascending rational power coefficients of a Bernstein basis polynomial, tabulated
from the signed binomial expansion. Binomial coefficients are computed by descending
factorials, avoiding the exponentially recursive definitional equations of `Nat.choose`. -/
def fastBasis (n k : ℕ) : Coefficients :=
  List.replicate k 0 ++ List.ofFn (fun j : Fin (n - k + 1) ↦
    (Nat.fast_choose n k : ℚ) * Nat.fast_choose (n - k) j * (-1) ^ (j : ℕ))

/-- The directly tabulated rational basis list evaluates to the Bernstein basis
function on the closed unit interval, for every pair of natural indices. -/
theorem evaluate_fastBasis (n k : ℕ) (x : unitInterval) :
    evaluate (fastBasis n k) x = bernstein n k x := by
  rw [fastBasis, evaluate_append, evaluate_zeroes, zero_add,
    List.length_replicate, evaluate_ofFn]
  simp only [_root_.Rat.cast_mul, _root_.Rat.cast_natCast, _root_.Rat.cast_pow,
    _root_.Rat.cast_neg, _root_.Rat.cast_one]
  simp only [← Nat.choose_eq_fast_choose]
  rw [bernstein_apply]
  have hbin : (∑ j : Fin (n - k + 1),
      (Nat.choose (n - k) j : ℝ) * (-1) ^ (j : ℕ) * (x : ℝ) ^ (j : ℕ)) =
      (1 - (x : ℝ)) ^ (n - k) := by
    calc
      _ = ∑ j ∈ Finset.range (n - k + 1),
          (-(x : ℝ)) ^ j * (1 : ℝ) ^ (n - k - j) * (n - k).choose j := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        conv_rhs => rw [neg_pow]
        simp only [one_pow, mul_one]
        ring
      _ = _ := by rw [← add_pow, sub_eq_add_neg, add_comm (1 : ℝ)]
  calc
    (x : ℝ) ^ k * (∑ j : Fin (n - k + 1),
        (n.choose k : ℝ) * (Nat.choose (n - k) j : ℝ) *
          (-1) ^ (j : ℕ) * (x : ℝ) ^ (j : ℕ)) =
      (n.choose k : ℝ) * (x : ℝ) ^ k * (∑ j : Fin (n - k + 1),
        (Nat.choose (n - k) j : ℝ) * (-1) ^ (j : ℕ) * (x : ℝ) ^ (j : ℕ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = _ := by rw [hbin]

/-- The ascending rational power coefficients obtained by summing the directly
tabulated Bernstein basis lists, scaled by the corresponding weights. -/
def fastExpansion (n : ℕ) (c : Fin (n + 1) → ℚ) : Coefficients :=
  sum (List.ofFn (fun k : Fin (n + 1) ↦ scale (c k) (fastBasis n k)))

/-- The directly tabulated expansion evaluates on the closed unit interval to the
weighted sum of Bernstein basis functions, with the rational weights cast to reals. -/
theorem evaluate_fastExpansion (n : ℕ) (c : Fin (n + 1) → ℚ) (x : unitInterval) :
    evaluate (fastExpansion n c) x =
      ∑ k : Fin (n + 1), (c k : ℝ) * bernstein n k x := by
  unfold fastExpansion
  rw [evaluate_sum, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  change evaluate (scale (c k) (fastBasis n k)) (x : ℝ) = _
  rw [evaluate_scale, evaluate_fastBasis]

/-- If the affine pullback to the unit interval is exactly the directly tabulated
Bernstein expansion and its weights have a positive common lower bound, the
coefficient list evaluates strictly positively throughout the closed interval `[a, b]`. -/
theorem eval_pos_on_Icc_of_fast_bernstein (p : Coefficients) (a b : ℚ) (hab : a < b)
    (n : ℕ) (c : Fin (n + 1) → ℚ) (δ : ℚ) (hδ : 0 < δ)
    (hc : ∀ k, δ ≤ c k)
    (heq : compose p [a, b - a] = fastExpansion n c)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) : 0 < evaluate p x := by
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr (_root_.Rat.cast_lt.mpr hab)
  let t : unitInterval := ⟨(x - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hba.le
    · exact (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have ht : evaluate [a, b - a] (t : ℝ) = x := by
    simp only [evaluate_cons, evaluate_nil, mul_zero, add_zero, _root_.Rat.cast_sub]
    dsimp [t]
    rw [mul_comm ((x - a) / (b - a)), mul_div_cancel₀ _ (ne_of_gt hba)]
    ring
  have hExpansion :
      evaluate (fastExpansion n c) t =
        (Polynomial.bernsteinExpansion n (fun k ↦ (c k : ℝ))).eval (t : ℝ) := by
    rw [evaluate_fastExpansion, Polynomial.eval_bernsteinExpansion]
  have hs : (δ : ℝ) ≤ evaluate (fastExpansion n c) t := by
    rw [hExpansion]
    exact Polynomial.le_eval_bernsteinExpansion n (fun k ↦ (c k : ℝ)) (δ : ℝ)
      (fun k ↦ _root_.Rat.cast_le.mpr (hc k)) t
  have h := congrArg (fun q ↦ evaluate q (t : ℝ)) heq
  rw [evaluate_compose, ht] at h
  rw [h]
  exact (_root_.Rat.cast_pos.mpr hδ).trans_le hs

/-- Exact equality of the directly computed affine pullback coefficients with
a Bernstein expansion whose weights have a positive common lower bound certifies
strict positivity on the entire closed interval with endpoints `a < b`. -/
theorem eval_pos_on_Icc_of_affine_fast_bernstein (n : ℕ) (p : Fin (n + 1) → ℚ)
    (a b : ℚ) (hab : a < b) (c : Fin (n + 1) → ℚ) (δ : ℚ) (hδ : 0 < δ)
    (hc : ∀ k, δ ≤ c k)
    (heq : affineCoefficients n p a (b - a) = fastExpansion n c)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    0 < evaluate (List.ofFn p) x := by
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr (_root_.Rat.cast_lt.mpr hab)
  let t : unitInterval := ⟨(x - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hba.le
    · exact (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have ht : (a : ℝ) + ((b - a : ℚ) : ℝ) * (t : ℝ) = x := by
    rw [_root_.Rat.cast_sub]
    dsimp [t]
    rw [mul_div_cancel₀ _ (ne_of_gt hba)]
    ring
  have hs : (δ : ℝ) ≤ evaluate (fastExpansion n c) t := by
    rw [evaluate_fastExpansion,
      ← Polynomial.eval_bernsteinExpansion n (fun k ↦ (c k : ℝ)) t]
    exact Polynomial.le_eval_bernsteinExpansion n (fun k ↦ (c k : ℝ)) (δ : ℝ)
      (fun k ↦ _root_.Rat.cast_le.mpr (hc k)) t
  have h := congrArg (fun q ↦ evaluate q (t : ℝ)) heq
  rw [evaluate_affineCoefficients, ht] at h
  rw [h]
  exact (_root_.Rat.cast_pos.mpr hδ).trans_le hs

end Polynomial.Rat
