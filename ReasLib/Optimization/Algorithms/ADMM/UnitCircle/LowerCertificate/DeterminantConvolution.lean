/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.IntLaurent
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentNumerators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer convolution for shifted Laurent determinants

The determinant numerator is the convolution of the two diagonal numerator lists
after subtracting the margin at exponent zero, minus the convolution of the cross
numerator list with its reversal. The direct coefficient formula agrees with this
dense computation. At a nonzero complex point, the convolution evaluates to the
corresponding difference of products of rational Laurent values.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

open Polynomial.RatLaurent
open scoped BigOperators

/-- Subtract the fixed margin numerator at index 256, the constant coefficient at offset −256. -/
def shiftedNumerators (p : List ℤ) : List ℤ :=
  Polynomial.Int.add p (Polynomial.Int.monomial 256 (-kappaNumerator))

/-- Subtract the integer convolution of `C` with its reversal from the convolution of
the shifted numerator lists `A` and `B`. -/
def determinantVector (A B C : List ℤ) : List ℤ :=
  Polynomial.Int.subtract (Polynomial.Int.multiply (shiftedNumerators A) (shiftedNumerators B))
    (Polynomial.Int.multiply C C.reverse)

/-- Subtract the fixed margin numerator from a coefficient lookup at index 256. -/
def shiftCoefficient (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  f k - if k = 256 then kappaNumerator else 0

/-- Reverse a width-513 coefficient lookup, returning zero beyond that width. -/
def reverseCoefficient (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < 513 then f (512 - k) else 0

/-- Compute a determinant coefficient by a finite sum using coefficient lookups,
which can be implemented by logarithmic indexing. -/
def directDeterminantCoefficient (A B C : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 513, if i ≤ k then
    shiftCoefficient A i * shiftCoefficient B (k - i) -
      C i * reverseCoefficient C (k - i)
    else 0

/-- Shifting a zero-default lookup agrees with looking up the margin-shifted list. -/
theorem shiftCoefficient_eq {p : List ℤ} {f : ℕ → ℤ}
    (hf : ∀ k, f k = p.getD k 0) (k : ℕ) :
    shiftCoefficient f k = (shiftedNumerators p).getD k 0 := by
  rw [shiftCoefficient, hf, shiftedNumerators, Polynomial.Int.coefficient_add,
    Polynomial.Int.coefficient_monomial]
  split_ifs <;> ring

/-- Reversing a zero-default lookup for a length-513 list agrees with the lookup in the
reversed list at every index. -/
theorem reverseCoefficient_eq {p : List ℤ} (hp : p.length = 513) {f : ℕ → ℤ}
    (hf : ∀ k, f k = p.getD k 0) (k : ℕ) :
    reverseCoefficient f k = p.reverse.getD k 0 := by
  by_cases hk : k < 513
  · rw [reverseCoefficient, ite_eq_left hk, hf]
    rw [List.getD_reverse k (by rw [hp]; exact hk), hp]
  · rw [reverseCoefficient, ite_eq_right hk, List.getD_eq_default _ _
      (by simpa only [List.length_reverse, hp] using Nat.le_of_not_gt hk)]

/-- Subtracting the margin numerator preserves the stored length of a length-513 list. -/
theorem shiftedNumerators_length {p : List ℤ} (hp : p.length = 513) :
    (shiftedNumerators p).length = 513 := by
  simp only [shiftedNumerators, Polynomial.Int.length_add, hp, Polynomial.Int.monomial,
    List.length_append, List.length_replicate, List.length_singleton]
  norm_num

/-- For three length-513 lists and lookups that agree with their zero-default coefficients,
the direct finite sum gives the coefficient of the integer determinant convolution in Horner form. -/
theorem directDeterminantCoefficient_eq {a b c : List ℤ}
    (ha : a.length = 513) (hb : b.length = 513) (hc : c.length = 513)
    {A B C : ℕ → ℤ} (hA : ∀ k, A k = a.getD k 0)
    (hB : ∀ k, B k = b.getD k 0) (hC : ∀ k, C k = c.getD k 0) (k : ℕ) :
    directDeterminantCoefficient A B C k = (determinantVector a b c).getD k 0 := by
  rw [determinantVector, Polynomial.Int.coefficient_subtract,
    Polynomial.Int.coefficient_multiply, Polynomial.Int.coefficient_multiply,
    shiftedNumerators_length ha, hc, ← Finset.sum_sub_distrib]
  unfold directDeterminantCoefficient
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ k
  · simp only [ite_eq_left hi, ← shiftCoefficient_eq hA, ← shiftCoefficient_eq hB,
      ← reverseCoefficient_eq hc hC, ← hC]
  · simp only [ite_eq_right hi, sub_self]

/-- The determinant convolution of three length-513 lists has stored length 1025,
including when trailing coefficients vanish. -/
theorem determinantVector_length {a b c : List ℤ}
    (ha : a.length = 513) (hb : b.length = 513) (hc : c.length = 513) :
    (determinantVector a b c).length = 1025 := by
  have hsa := shiftedNumerators_length ha
  have hsb := shiftedNumerators_length hb
  have hcr : c.reverse.length = 513 := by rw [List.length_reverse, hc]
  have hna : shiftedNumerators a ≠ [] := by intro h; rw [h] at hsa; cases hsa
  have hnb : shiftedNumerators b ≠ [] := by intro h; rw [h] at hsb; cases hsb
  have hnc : c ≠ [] := by intro h; rw [h] at hc; cases hc
  have hncr : c.reverse ≠ [] := by intro h; rw [h] at hcr; cases hcr
  rw [determinantVector, Polynomial.Int.subtract, Polynomial.Int.length_add, Polynomial.Int.length_scale,
    Polynomial.Int.length_multiply hna hnb, Polynomial.Int.length_multiply hnc hncr,
    hsa, hsb, hc, hcr]
  norm_num

/-- A length-1025 list equals the stored integer determinant convolution if its entries
agree at all 1025 indices with the direct finite sum evaluated on the zero-default
lookups of the three length-513 input lists. -/
theorem determinantVector_eq_of_coefficients {r a b c : List ℤ}
    (hr : r.length = 1025) (ha : a.length = 513) (hb : b.length = 513) (hc : c.length = 513)
    {A B C : ℕ → ℤ} (hA : ∀ k, A k = a.getD k 0)
    (hB : ∀ k, B k = b.getD k 0) (hC : ∀ k, C k = c.getD k 0)
    (h : ∀ i : Fin 1025, r.getD i.val 0 = directDeterminantCoefficient A B C i.val) :
    r = determinantVector a b c := by
  apply List.ext_getD r _ 0 1025 hr (determinantVector_length ha hb hc)
  intro i
  exact (h i).trans (directDeterminantCoefficient_eq ha hb hc hA hB hC i.val)

/-- Dense rational Laurent expression for the start endpoint determinant,
with exponents starting at −512. -/
def startDeterminantLaurent : Laurent :=
  ofIntCoefficients (-512) determinantDenominator startDeterminantNumerators

/-- Dense rational Laurent expression for the lower endpoint determinant,
with exponents starting at −512. -/
def lowerDeterminantLaurent : Laurent :=
  ofIntCoefficients (-512) determinantDenominator lowerDeterminantNumerators

/-- The fixed integer margin divided by the common denominator equals κ. -/
lemma kappa_ratio_complex : (kappaNumerator : ℂ) / (Leaves.diagonalDenominator : ℂ) =
    (ADMM.RefinedEndpoint.Data.kappa : ℂ) := by
  have h := congrArg (fun x : ℚ ↦ (x : ℂ)) kappa_ratio
  simpa only [Rat.cast_div, Rat.cast_intCast] using h

/-- At a nonzero complex point, shifting the central coefficient at offset −256
subtracts exactly the fixed scalar margin. -/
theorem evaluate_shiftedNumerators (p : List ℤ) {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent
      (ofIntCoefficients (-256) Leaves.diagonalDenominator (shiftedNumerators p)) z =
      evaluateLaurent (ofIntCoefficients (-256) Leaves.diagonalDenominator p) z -
        (ADMM.RefinedEndpoint.Data.kappa : ℂ) := by
  rw [shiftedNumerators, evaluate_ofIntCoefficients_add _ _ _ _ hz]
  have h := evaluate_ofIntCoefficients_monomial 256 Leaves.diagonalDenominator (-kappaNumerator) hz
  norm_num only [Nat.cast_ofNat] at h
  rw [h, Int.cast_neg, neg_div, kappa_ratio_complex]
  ring

/-- At a nonzero complex point, the dense integer convolution evaluates to the product of
the two margin-shifted Laurent values minus the product for `C` and its reversal. -/
theorem evaluate_determinantVector (A B C : List ℤ) {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (ofIntCoefficients (-512) determinantDenominator (determinantVector A B C)) z =
      (evaluateLaurent (ofIntCoefficients (-256) Leaves.diagonalDenominator A) z -
        (ADMM.RefinedEndpoint.Data.kappa : ℂ)) *
      (evaluateLaurent (ofIntCoefficients (-256) Leaves.diagonalDenominator B) z -
        (ADMM.RefinedEndpoint.Data.kappa : ℂ)) -
      evaluateLaurent (ofIntCoefficients (-256) Leaves.diagonalDenominator C) z *
        evaluateLaurent (ofIntCoefficients (-256) Leaves.diagonalDenominator C.reverse) z := by
  rw [determinantVector, Polynomial.Int.subtract, evaluate_ofIntCoefficients_add _ _ _ _ hz,
    evaluate_ofIntCoefficients_scale _ _ _ _ hz]
  have hm (p q : List ℤ) := evaluate_ofIntCoefficients_multiply (-256) (-256)
    Leaves.diagonalDenominator Leaves.diagonalDenominator p q hz
  norm_num only [Int.reduceAdd] at hm
  rw [show determinantDenominator =
    Leaves.diagonalDenominator * Leaves.diagonalDenominator from rfl]
  rw [hm, hm, evaluate_shiftedNumerators _ hz, evaluate_shiftedNumerators _ hz]
  norm_num
  ring

end ADMM.UnitCircle.LowerCertificate.Determinant
