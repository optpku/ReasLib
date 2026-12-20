/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.IntCoefficients
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Integer coefficient caches for Chebyshev polynomials

A valid cache stores the coefficients of the first-kind Chebyshev polynomials
in ascending powers. Validity checks the two initial rows and the recurrence
`T_{m+2} = 2 X T_{m+1} - T_m` through the requested degree. Each row has the
expected length, coefficients of the opposite parity vanish, and Horner
evaluation agrees with polynomial evaluation over the reals.

Integer-weighted Chebyshev sums can be expanded by adding scaled rows or by
computing each monomial coefficient directly. The direct coefficient sum
can discard rows of insufficient degree or the wrong parity.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate

open scoped BigOperators
open Polynomial

/-- An ascending first-kind Chebyshev coefficient cache has seed lists `[1]` and `[0, 1]`.
For each `m : Fin (N - 1)`, the next list is computed by doubling and shifting the
preceding list by one coefficient, then adding the negation of the list at index `m`. -/
def ChebyshevCacheValid (T : ℕ → List ℤ) (N : ℕ) : Prop :=
  T 0 = [1] ∧ T 1 = [0, 1] ∧ ∀ m : Fin (N - 1),
    T (m.val + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (T (m.val + 1)))
      (Polynomial.Int.scale (-1) (T m))

/-- Decide cache validity by checking both seed lists and the finite family of
coefficient-list recurrence equalities. -/
instance instDecidableChebyshevCacheValid (T : ℕ → List ℤ) (N : ℕ) :
    Decidable (ChebyshevCacheValid T N) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Row `m` of a first-kind Chebyshev coefficient cache valid through `N`
has length `m + 1` whenever `m ≤ N`. -/
theorem chebyshevCache_length {T : ℕ → List ℤ} {N : ℕ}
    (hT : ChebyshevCacheValid T N) {m : ℕ} (hm : m ≤ N) :
    (T m).length = m + 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [hT.1]
  | one => simp [hT.2.1]
  | more m ih0 ih1 =>
    rw [hT.2.2 ⟨m, by omega⟩, Polynomial.Int.length_add, List.length_cons,
      Polynomial.Int.length_scale, Polynomial.Int.length_scale, ih1 (by omega), ih0 (by omega)]
    omega

/-- In a first-kind Chebyshev cache valid through `N`, the zero-default coefficient
at index `j` of row `m ≤ N` vanishes whenever `m` and `j` have different parity.
This follows from the cache recurrence. -/
theorem chebyshevCache_getD_eq_zero_of_parity_ne {T : ℕ → List ℤ} {N : ℕ}
    (hT : ChebyshevCacheValid T N) {m : ℕ} (hm : m ≤ N)
    (j : ℕ) (hpar : m % 2 ≠ j % 2) : (T m).getD j 0 = 0 := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [hT.1]
    cases j with
    | zero => simp at hpar
    | succ j => simp
  | one =>
    rw [hT.2.1]
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => simp at hpar
      | succ j => simp
  | more m ih0 ih1 =>
    rw [hT.2.2 ⟨m, by omega⟩, Polynomial.Int.coefficient_add]
    cases j with
    | zero =>
      rw [List.getD_cons_zero, Polynomial.Int.coefficient_scale]
      have h0 : (T m).getD 0 0 = 0 := by apply ih0 <;> omega
      rw [h0]
      ring
    | succ j =>
      rw [List.getD_cons_succ,
        Polynomial.Int.coefficient_scale, Polynomial.Int.coefficient_scale]
      have h0 : (T m).getD (j + 1) 0 = 0 := by apply ih0 <;> omega
      have h1 : (T (m + 1)).getD j 0 = 0 := by apply ih1 <;> omega
      rw [h0, h1]
      ring

/-- At every index `m ≤ N`, rational Horner evaluation of the valid cache row `T m`
at a real number agrees with evaluation of the first-kind Chebyshev polynomial. -/
theorem chebyshevCache_sound {T : ℕ → List ℤ} {N : ℕ}
    (h : ChebyshevCacheValid T N) {m : ℕ} (hm : m ≤ N) (x : ℝ) :
    Polynomial.Rat.evaluate (Polynomial.Int.toRational (T m)) x =
      (Chebyshev.T ℝ (m : ℤ)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [h.1, Polynomial.Int.toRational]
  | one => norm_num [h.2.1, Polynomial.Int.toRational]
  | more m ih0 ih1 =>
    rw [h.2.2 ⟨m, by omega⟩, Polynomial.Int.cast_add]
    change Polynomial.Rat.evaluate (Polynomial.Rat.add
      (0 :: Polynomial.Int.toRational (Polynomial.Int.scale 2 (T (m + 1))))
      (Polynomial.Int.toRational (Polynomial.Int.scale (-1) (T m)))) x = _
    rw [Polynomial.Rat.evaluate_add, Polynomial.Rat.evaluate_cons, Polynomial.Int.cast_scale,
      Polynomial.Int.cast_scale, Polynomial.Rat.evaluate_scale, Polynomial.Rat.evaluate_scale,
      ih1 (by omega), ih0 (by omega)]
    have he := congrArg (fun p : ℝ[X] ↦ p.eval x) (Chebyshev.T_add_two ℝ (m : ℤ))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at he
    push_cast at he ⊢
    rw [he]
    norm_num
    ring

namespace IntegerCoefficients

/-- Form the ascending integer coefficient list by scaling row `T k` by `c k`
for each index through `n` and summing the lists with zero padding. -/
def chebyshevTransform (T : ℕ → List ℤ) (n : ℕ) (c : Fin (n + 1) → ℤ) : List ℤ :=
  Polynomial.Int.sum (List.ofFn (fun k : Fin (n + 1) ↦ Polynomial.Int.scale (c k) (T k)))

/-- For a valid first-kind Chebyshev cache through `N` and `n ≤ N`, real Horner
evaluation of the rationally cast transform equals the sum of the first-kind
Chebyshev values through `n` weighted by `c`. -/
theorem evaluate_chebyshevTransform (T : ℕ → List ℤ) (N : ℕ)
    (hT : ChebyshevCacheValid T N) (n : ℕ) (hn : n ≤ N)
    (c : Fin (n + 1) → ℤ) (x : ℝ) :
    Polynomial.Rat.evaluate (Polynomial.Int.toRational (chebyshevTransform T n c)) x =
      ∑ k : Fin (n + 1), (c k : ℝ) * (Chebyshev.T ℝ (k : ℤ)).eval x := by
  rw [chebyshevTransform, Polynomial.Int.cast_sum, List.map_ofFn,
    Polynomial.Rat.evaluate_sum, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  have hk : k.val ≤ N := (Nat.lt_succ_iff.mp k.isLt).trans hn
  change Polynomial.Rat.evaluate (Polynomial.Int.toRational (Polynomial.Int.scale (c k) (T k))) x = _
  rw [Polynomial.Int.cast_scale, Polynomial.Rat.evaluate_scale, chebyshevCache_sound hT hk x]
  simp only [_root_.Rat.cast_intCast]

end IntegerCoefficients

namespace DeterminantPolynomial

/-- Compute coefficient `j` as the weighted sum of the entries in rows `0` through `n`,
using zero for entries beyond the end of a row. -/
def directChebCoefficient (T : ℕ → List ℤ) (n : ℕ)
    (c : Fin (n + 1) → ℤ) (j : ℕ) : ℤ :=
  ∑ k : Fin (n + 1), c k * (T k).getD j 0

/-- Compute coefficient `j` as a weighted sum over rows `k ≤ n`. Include only
rows with `j ≤ k` and the same parity as `j`, using zero for every excluded term
and for entries beyond the end of a row. -/
def sparseChebCoefficient (T : ℕ → List ℤ) (n : ℕ)
    (c : Fin (n + 1) → ℤ) (j : ℕ) : ℤ :=
  ∑ k : Fin (n + 1), if j ≤ (k : ℕ) ∧ (k : ℕ) % 2 = j % 2 then
    c k * (T k).getD j 0 else 0

/-- For a first-kind Chebyshev cache valid through `N` and `n ≤ N`, the sparse
and direct weighted coefficients agree at every index `j`. The degree and parity
guards skip only zero coefficients. -/
theorem sparseChebCoefficient_eq (T : ℕ → List ℤ) (N : ℕ)
    (hT : ChebyshevCacheValid T N) (n : ℕ) (hn : n ≤ N)
    (c : Fin (n + 1) → ℤ) (j : ℕ) :
    sparseChebCoefficient T n c j = directChebCoefficient T n c j := by
  unfold sparseChebCoefficient directChebCoefficient
  apply Finset.sum_congr rfl
  intro k _
  have hk : (k : ℕ) ≤ N := (Nat.lt_succ_iff.mp k.isLt).trans hn
  split_ifs with h
  · rfl
  · by_cases hj : j ≤ (k : ℕ)
    · have hp : (k : ℕ) % 2 ≠ j % 2 := fun hp => h ⟨hj, hp⟩
      rw [chebyshevCache_getD_eq_zero_of_parity_ne hT hk j hp, mul_zero]
    · have hlen : (T k).length ≤ j := by
        rw [_root_.ADMM.UnitCircle.LowerCertificate.chebyshevCache_length hT hk]
        omega
      rw [List.getD_eq_default _ 0 hlen, mul_zero]

/-- Tabulate the weighted row coefficients in ascending order through degree `n`.
Computing each coefficient directly avoids constructing and extracting
intermediate shifted coefficient lists. -/
def directChebExpansion (T : ℕ → List ℤ) (n : ℕ)
    (c : Fin (n + 1) → ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (n + 1) ↦ directChebCoefficient T n c j)

end DeterminantPolynomial

end ADMM.UnitCircle.LowerCertificate

namespace Polynomial.Int

open scoped BigOperators
open ADMM.UnitCircle.LowerCertificate

/-- For a first-kind Chebyshev cache valid through `N` and `n ≤ N`, real Horner
evaluation of the rationally cast direct expansion at `x` equals the sum of
the first-kind Chebyshev values through degree `n` weighted by `c`. -/
theorem evaluate_directChebyshevTransform (T : ℕ → List ℤ) (N : ℕ)
    (hT : ChebyshevCacheValid T N) (n : ℕ) (hn : n ≤ N)
    (c : Fin (n + 1) → ℤ) (x : ℝ) :
    Polynomial.Rat.evaluate (toRational (DeterminantPolynomial.directChebExpansion T n c)) x =
      ∑ k : Fin (n + 1), (c k : ℝ) * (Chebyshev.T ℝ (k : ℤ)).eval x := by
  simp only [toRational, DeterminantPolynomial.directChebExpansion,
    List.map_ofFn, Function.comp_def]
  rw [Polynomial.Rat.evaluate_ofFn]
  have hcast (j : Fin (n + 1)) :
      (((DeterminantPolynomial.directChebCoefficient T n c j : ℤ) : ℚ) : ℝ) =
        ∑ k : Fin (n + 1), (c k : ℝ) * ((T k).getD j 0 : ℝ) := by
    calc
      _ = (DeterminantPolynomial.directChebCoefficient T n c j : ℝ) :=
        _root_.Rat.cast_intCast _
      _ = _ := by
        simp only [DeterminantPolynomial.directChebCoefficient,
          _root_.Int.cast_sum, _root_.Int.cast_mul]
  simp only [hcast, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hk : (k : ℕ) ≤ N := (Nat.lt_succ_iff.mp k.isLt).trans hn
  have hlen : (T k).length ≤ n + 1 := by
    rw [chebyshevCache_length hT hk]
    exact Nat.succ_le_of_lt k.isLt
  calc
    (∑ j : Fin (n + 1), ((c k : ℝ) * ((T k).getD j 0 : ℝ)) * x ^ (j : ℕ)) =
        (c k : ℝ) * ∑ j : Fin (n + 1), ((T k).getD j 0 : ℝ) * x ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    _ = (c k : ℝ) * Polynomial.Rat.evaluate (toRational (T k)) x := by
      rw [← evaluate_getD (n + 1) (T k) hlen x, Polynomial.Rat.evaluate_ofFn]
      congr 1
    _ = _ := by rw [chebyshevCache_sound hT hk x]

/-- For a first-kind Chebyshev cache valid through `N` and `n ≤ N`, the rationally
cast direct expansion and the padded sum of scaled rows have equal real Horner evaluations. -/
theorem evaluate_directChebyshevTransform_eq (T : ℕ → List ℤ) (N : ℕ)
    (hT : ChebyshevCacheValid T N) (n : ℕ) (hn : n ≤ N)
    (c : Fin (n + 1) → ℤ) (x : ℝ) :
    Polynomial.Rat.evaluate (toRational (DeterminantPolynomial.directChebExpansion T n c)) x =
      Polynomial.Rat.evaluate (toRational (IntegerCoefficients.chebyshevTransform T n c)) x := by
  rw [evaluate_directChebyshevTransform T N hT n hn,
    IntegerCoefficients.evaluate_chebyshevTransform T N hT n hn]

end Polynomial.Int
