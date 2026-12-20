/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurent
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normalization of rational Laurent term lists

This file defines insertion sorting by integer exponent and a bounded-depth
merge sort that preserves the list up to permutation at every depth. Term
collection adds coefficients of adjacent equal exponents and discards zero
coefficients.

`ADMM.UnitCircle.LowerCertificate.Division.normalForm` uses merge sort at
depth 14 followed by term collection. This preserves the value at every complex
input, so equality of the resulting lists certifies equality of evaluations.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate

/-- Exposed structural sorting code, so every normalization is kernel executable. -/
def exponentInsert (e : ℤ × ℚ) : Laurent → Laurent
  | [] => [e]
  | f :: p => if e.1 ≤ f.1 then e :: f :: p else f :: exponentInsert e p

/-- Sort a sparse rational Laurent list by exponent using exposed structural insertion recursion. -/
def exponentSort : Laurent → Laurent
  | [] => []
  | e :: p => exponentInsert e (exponentSort p)

/-- Exposed exponent insertion agrees with ordered insertion by the exponent comparison. -/
theorem exponentInsert_eq (e : ℤ × ℚ) (p : Laurent) :
    exponentInsert e p = p.orderedInsert (fun e f ↦ e.1 ≤ f.1) e := by
  induction p with
  | nil => simp only [exponentInsert, List.orderedInsert_nil]
  | cons f p ih => simp only [exponentInsert, List.orderedInsert_cons, ih]

/-- Exposed exponent sorting agrees with insertion sort by the exponent comparison. -/
theorem exponentSort_eq (p : Laurent) :
    exponentSort p = p.insertionSort (fun e f ↦ e.1 ≤ f.1) := by
  induction p with
  | nil => simp only [exponentSort, List.insertionSort_nil]
  | cons e p ih => rw [exponentSort, ih, exponentInsert_eq, List.insertionSort_cons]

/-- Sorting a finite Laurent expression preserves its exact evaluation. -/
theorem evaluateLaurent_insertionSort (p : Laurent) (z : ℂ) :
    evaluateLaurent (p.insertionSort (fun e f ↦ e.1 ≤ f.1)) z =
      evaluateLaurent p z :=
  evaluateLaurent_perm (List.perm_insertionSort (fun e f : ℤ × ℚ ↦ e.1 ≤ f.1) p) z

end ADMM.UnitCircle.LowerCertificate

namespace ADMM.UnitCircle.LowerCertificate.Division

/-- A structurally recursive merge with explicit fuel. Correctness is used
only when the fuel is at least the sum of the two input lengths. -/
def mergeTerms : ℕ → Laurent → Laurent → Laurent
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, e :: p, f :: q =>
    if e.1 ≤ f.1 then e :: mergeTerms n p (f :: q)
      else f :: mergeTerms n (e :: p) q

/-- With fuel at least the combined input lengths, merging gives a permutation of the concatenated Laurent lists. -/
theorem mergeTerms_perm (n : ℕ) (p q : Laurent) (hn : p.length + q.length ≤ n) :
    (mergeTerms n p q).Perm (p ++ q) := by
  induction n generalizing p q with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases p with
    | nil => simp only [mergeTerms, List.nil_append]; exact List.Perm.refl _
    | cons e p =>
      cases q with
      | nil => simp only [mergeTerms, List.append_nil]; exact List.Perm.refl _
      | cons f q =>
        simp only [mergeTerms]
        split_ifs with he
        · exact (ih p (f :: q) (by simp only [List.length_cons] at hn ⊢; omega)).cons e
        · exact ((ih (e :: p) q (by simp only [List.length_cons] at hn ⊢; omega)).cons f).trans
            List.perm_middle.symm

/-- Merge-sort Laurent terms up to the given depth by splitting the list in half
and merging the recursively processed halves. Every depth preserves the input
permutation, so equality of finite normal forms needs no sortedness hypothesis
to imply equality of evaluations. -/
def sortTerms : ℕ → Laurent → Laurent
  | 0, p => p
  | _ + 1, [] => []
  | _ + 1, [e] => [e]
  | n + 1, e :: f :: p =>
    let src := e :: f :: p
    let left := sortTerms n (src.take (src.length / 2))
    let right := sortTerms n (src.drop (src.length / 2))
    mergeTerms (left.length + right.length) left right

/-- Bounded-depth merge sorting gives a permutation of the original Laurent list at every depth. -/
theorem sortTerms_perm (n : ℕ) (p : Laurent) : (sortTerms n p).Perm p := by
  induction n generalizing p with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases p with
    | nil => exact List.Perm.refl _
    | cons e p =>
      cases p with
      | nil => exact List.Perm.refl _
      | cons f p =>
        let src := e :: f :: p
        let l := src.take (src.length / 2)
        let r := src.drop (src.length / 2)
        change (mergeTerms ((sortTerms n l).length + (sortTerms n r).length)
          (sortTerms n l) (sortTerms n r)).Perm src
        have h := (mergeTerms_perm _ (sortTerms n l) (sortTerms n r) le_rfl).trans
          ((ih l).append (ih r))
        simpa only [l, r, List.take_append_drop] using h

/-- Adjacent equal exponents are combined, and zero coefficients are removed. -/
def combineHead (e : ℤ × ℚ) : Laurent → Laurent
  | [] => if e.2 = 0 then [] else [e]
  | f :: p =>
    if e.1 = f.1 then
      if e.2 + f.2 = 0 then p else (e.1, e.2 + f.2) :: p
    else if e.2 = 0 then f :: p else e :: f :: p

/-- Collect adjacent Laurent terms with equal exponents and remove zero coefficients by processing the list from right to left. -/
def collectTerms : Laurent → Laurent
  | [] => []
  | e :: p => combineHead e (collectTerms p)

/-- Combining a head term adds its coefficient times its integer power to the tail evaluation at any complex point. -/
theorem evaluate_combineHead (e : ℤ × ℚ) (p : Laurent) (z : ℂ) :
    evaluateLaurent (combineHead e p) z = (e.2 : ℂ) * z ^ e.1 + evaluateLaurent p z := by
  cases p with
  | nil =>
    simp only [combineHead]
    split_ifs with he <;> simp [he]
  | cons f p =>
    simp only [combineHead]
    split_ifs with hef he hef0
    · have heC : (e.2 : ℂ) + (f.2 : ℂ) = 0 := by exact_mod_cast he
      simp only [evaluateLaurent_cons, ← hef]
      linear_combination -z ^ e.1 * heC
    · simp only [evaluateLaurent_cons, Rat.cast_add, ← hef]
      ring
    · simp [hef0]
    · rfl

/-- Collecting adjacent Laurent terms preserves evaluation at every complex point. -/
theorem evaluate_collectTerms (p : Laurent) (z : ℂ) :
    evaluateLaurent (collectTerms p) z = evaluateLaurent p z := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [collectTerms, evaluate_combineHead, ih, evaluateLaurent_cons]

/-- Compute an exact normal form for finite rational Laurent identities by sorting
at depth 14 and collecting adjacent terms. -/
def normalForm (p : Laurent) : Laurent := collectTerms (sortTerms 14 p)

/-- Depth-14 sorting followed by term collection preserves evaluation at every complex point. -/
theorem evaluate_normalForm (p : Laurent) (z : ℂ) :
    evaluateLaurent (normalForm p) z = evaluateLaurent p z := by
  rw [normalForm, evaluate_collectTerms]
  exact ((sortTerms_perm 14 p).map (fun e : ℤ × ℚ ↦ (e.2 : ℂ) * z ^ e.1)).sum_eq

/-- Equality of checked finite normal forms gives exact complex evaluation. -/
theorem evaluate_eq_of_normalForm {p q : Laurent} (h : normalForm p = normalForm q) (z : ℂ) :
    evaluateLaurent p z = evaluateLaurent q z := by
  rw [← evaluate_normalForm p z, h, evaluate_normalForm]

end ADMM.UnitCircle.LowerCertificate.Division
