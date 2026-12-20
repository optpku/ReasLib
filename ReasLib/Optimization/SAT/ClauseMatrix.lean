/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.SAT
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import all ReasLib.Optimization.SAT

/-!
# Signed clause matrices for SAT

Each row of a signed integer matrix encodes a clause, with entries `1` and
`-1` marking positive and negative literals. The inequality bound for a row
is one minus its negative-entry count. In the other direction a SAT instance
gives a signed occurrence matrix whose product with an integer vector
evaluates the clause objectives.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.5.
-/

public section

open scoped BigOperators

namespace SAT

/-- The type of integer matrices with `m` rows and `n` columns used for signed clause encodings. -/
abbrev ClauseMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

namespace ClauseMatrix

/-- The matrix `A` has signed clause entries when every coefficient is one of `-1`, `0`, or `1`. -/
def hasSignedEntries {m n : ℕ} (A : ClauseMatrix m n) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

/-- Unfolding `hasSignedEntries A` gives the pointwise condition `A i j ∈ {-1, 0, 1}`. -/
theorem hasSignedEntries_iff {m n : ℕ} {A : ClauseMatrix m n} :
    hasSignedEntries A ↔ ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := by
  rfl

/-- The rowwise count `n(A)` sums the indicators of the entries equal to `-1`. -/
def negativeCount {m n : ℕ} (A : ClauseMatrix m n) : Fin m → ℤ :=
  fun i ↦ ∑ j : Fin n, if A i j = -1 then (1 : ℤ) else 0

/-- Expanding `negativeCount A i` gives the rowwise sum of the `-1` indicators. -/
theorem negativeCount_eq_sum {m n : ℕ} (A : ClauseMatrix m n) (i : Fin m) :
    negativeCount A i = ∑ j : Fin n, if A i j = -1 then (1 : ℤ) else 0 := by
  rfl

/-- The right-hand side for each row of `A` is one minus the number of entries equal to `-1`. -/
def rhs {m n : ℕ} (A : ClauseMatrix m n) : Fin m → ℤ :=
  fun i ↦ 1 - negativeCount A i

/-- The value `rhs A i` is one minus the negative-entry count of row `i`. -/
theorem rhs_eq {m n : ℕ} (A : ClauseMatrix m n) (i : Fin m) :
    rhs A i = 1 - negativeCount A i := by
  rfl

/-- The clause encoded by row `i` contains the positive literals at the `1`-entries and the
negative literals at the `-1`-entries. -/
def clause {m n : ℕ} (A : ClauseMatrix m n) (i : Fin m) : SAT.Clause n :=
  ((Finset.univ.filter fun j : Fin n ↦ A i j = 1).image SAT.Literal.pos) ∪
    ((Finset.univ.filter fun j : Fin n ↦ A i j = -1).image SAT.Literal.neg)

/-- A positive literal belongs to the row clause exactly when the matrix entry is `1`. -/
theorem pos_mem_clause_iff {m n : ℕ} {A : ClauseMatrix m n} (i : Fin m) (j : Fin n) :
    SAT.Literal.pos j ∈ clause A i ↔ A i j = 1 := by
  simp [clause]

/-- A negative literal belongs to the row clause exactly when the matrix entry is `-1`. -/
theorem neg_mem_clause_iff {m n : ℕ} {A : ClauseMatrix m n} (i : Fin m) (j : Fin n) :
    SAT.Literal.neg j ∈ clause A i ↔ A i j = -1 := by
  simp [clause]

/-- The signed matrix `A` determines a SAT instance by interpreting each row as a clause. -/
@[expose] def toInstance {m n : ℕ} (A : ClauseMatrix m n) : SAT.Instance :=
  SAT.Instance.ofClauses fun i ↦ clause A i

/-- The SAT instance built from `A` has the same variable count as the matrix column count. -/
theorem toInstance_n {m n : ℕ} (A : ClauseMatrix m n) :
    (toInstance A).n = n := by
  simpa [toInstance] using SAT.Instance.ofClauses_n (fun i ↦ clause A i)

/-- The SAT instance built from `A` has the same clause count as the matrix row count. -/
theorem toInstance_m {m n : ℕ} (A : ClauseMatrix m n) :
    (toInstance A).m = m := by
  simpa [toInstance] using SAT.Instance.ofClauses_m (fun i ↦ clause A i)

end ClauseMatrix

namespace Instance

/-- The clause matrix entry is the positive occurrence indicator minus the negative occurrence
indicator. It is zero when both signs occur or when neither sign occurs. -/
@[expose] def constraintMatrix (I : SAT.Instance) : Matrix (Fin I.m) (Fin I.n) ℤ :=
  fun i j ↦
    (if Literal.pos j ∈ I.clauses i then (1 : ℤ) else 0) -
      (if Literal.neg j ∈ I.clauses i then (1 : ℤ) else 0)

/-- Expanding `I.constraintMatrix` yields the row/column entry used in the SAT inequality
translation. -/
theorem constraintMatrix_apply (I : SAT.Instance) (i : Fin I.m) (j : Fin I.n) :
    I.constraintMatrix i j =
      (if Literal.pos j ∈ I.clauses i then (1 : ℤ) else 0) -
        (if Literal.neg j ∈ I.clauses i then (1 : ℤ) else 0) := by
  -- Evaluating the matrix exposes the two signed occurrence indicators.
  rfl

/-- The function `I.negativeCount` records how many negative literals occur in each clause. -/
@[expose] def negativeCount (I : SAT.Instance) : Fin I.m → ℤ :=
  fun i ↦ (I.clauses i).negativeCount

/-- Expanding `I.negativeCount i` yields the sum of the negative-literal indicators in the
`i`-th clause. -/
theorem negativeCount_eq_sum (I : SAT.Instance) (i : Fin I.m) :
    I.negativeCount i =
      Finset.sum (I.clauses i) fun l ↦
        match l with
        | Literal.pos _ => (0 : ℤ)
        | Literal.neg _ => 1 := by
  -- Unfold the instance statistic and cast the defining natural-number sum to `ℤ`.
  rw [negativeCount, SAT.Clause.negativeCount, Nat.cast_sum]
  -- Each literal's `0` or `1` contribution is unchanged by the cast.
  refine Finset.sum_congr rfl ?_
  intro l _hl
  cases l <;> rfl

/-- The right-hand side of the signed clause inequalities is one minus the negative-literal count
in each clause. -/
@[expose] def rhs (I : SAT.Instance) : Fin I.m → ℤ :=
  fun i ↦ 1 - I.negativeCount i

/-- The bound in row `i` is one minus the number of negative literals in clause `i`. -/
theorem rhs_eq (I : SAT.Instance) (i : Fin I.m) :
    I.rhs i = 1 - I.negativeCount i := by
  -- Evaluating the right-hand side exposes its defining subtraction.
  rfl

end Instance

namespace Clause

/-- The clause objective at an integer vector is the sum of its coordinates weighted by the
positive literal membership indicators minus the negative literal membership indicators. -/
theorem signedMembershipSum_eq_objective
    {n : ℕ} (C : SAT.Clause n) (x : Fin n → ℤ) :
    (∑ j : Fin n,
        ((if Literal.pos j ∈ C then (1 : ℤ) else 0) -
          (if Literal.neg j ∈ C then (1 : ℤ) else 0)) * x j) = C.objective x := by
  classical
  -- Induct over the literals; inserting one literal changes exactly its signed coordinate.
  unfold SAT.Clause.objective
  induction C using Finset.induction_on with
  | empty => simp
  | @insert l C hl ih =>
      cases l with
      | pos j =>
          rw [Finset.sum_insert hl]
          calc
            (∑ k,
                ((if Literal.pos k ∈ insert (Literal.pos j) C then (1 : ℤ) else 0) -
                  (if Literal.neg k ∈ insert (Literal.pos j) C then (1 : ℤ) else 0)) *
                    x k) =
                ∑ k, ((if k = j then x k else 0) +
                  ((if Literal.pos k ∈ C then (1 : ℤ) else 0) -
                    (if Literal.neg k ∈ C then (1 : ℤ) else 0)) * x k) := by
                  refine Finset.sum_congr rfl ?_
                  intro k _hk
                  by_cases hkj : k = j
                  · subst k
                    by_cases hneg : Literal.neg j ∈ C
                    · simp [hl, hneg]
                    · simp [hl, hneg]
                  · simp [hkj]
            _ = (∑ k, if k = j then x k else 0) +
                  ∑ k,
                    ((if Literal.pos k ∈ C then (1 : ℤ) else 0) -
                      (if Literal.neg k ∈ C then (1 : ℤ) else 0)) * x k :=
                Finset.sum_add_distrib
            _ = x j +
                  ∑ k,
                    ((if Literal.pos k ∈ C then (1 : ℤ) else 0) -
                      (if Literal.neg k ∈ C then (1 : ℤ) else 0)) * x k := by
                rw [Fintype.sum_ite_eq']
            _ = x j + ∑ l ∈ C,
                  match l with
                  | Literal.pos k => x k
                  | Literal.neg k => -x k := congrArg (fun z : ℤ ↦ x j + z) ih
      | neg j =>
          rw [Finset.sum_insert hl]
          calc
            (∑ k,
                ((if Literal.pos k ∈ insert (Literal.neg j) C then (1 : ℤ) else 0) -
                  (if Literal.neg k ∈ insert (Literal.neg j) C then (1 : ℤ) else 0)) *
                    x k) =
                ∑ k, ((if k = j then -x k else 0) +
                  ((if Literal.pos k ∈ C then (1 : ℤ) else 0) -
                    (if Literal.neg k ∈ C then (1 : ℤ) else 0)) * x k) := by
                  refine Finset.sum_congr rfl ?_
                  intro k _hk
                  by_cases hkj : k = j
                  · subst k
                    by_cases hpos : Literal.pos j ∈ C
                    · simp [hl, hpos]
                    · simp [hl, hpos]
                  · simp [hkj]
            _ = (∑ k, if k = j then -x k else 0) +
                  ∑ k,
                    ((if Literal.pos k ∈ C then (1 : ℤ) else 0) -
                      (if Literal.neg k ∈ C then (1 : ℤ) else 0)) * x k :=
                Finset.sum_add_distrib
            _ = -x j +
                  ∑ k,
                    ((if Literal.pos k ∈ C then (1 : ℤ) else 0) -
                      (if Literal.neg k ∈ C then (1 : ℤ) else 0)) * x k := by
                rw [Fintype.sum_ite_eq']
            _ = -x j + ∑ l ∈ C,
                  match l with
                  | Literal.pos k => x k
                  | Literal.neg k => -x k := congrArg (fun z : ℤ ↦ -x j + z) ih

end Clause

namespace Instance

/-- Multiplying the signed clause row `i` by any integer vector `x` gives the objective of
clause `i` at `x`. -/
theorem constraintMatrix_mulVec_eq_objective
    (I : SAT.Instance) (i : Fin I.m) (x : Fin I.n → ℤ) :
    Matrix.mulVec I.constraintMatrix x i = (I.clauses i).objective x := by
  rw [Matrix.mulVec_apply_eq_sum]
  simpa only [constraintMatrix_apply] using
    (I.clauses i).signedMembershipSum_eq_objective x

end Instance
end SAT
