/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Equitable bicolorings of integer matrices

A column bicoloring partitions the columns into red and blue sets. It is
equitable when the difference between the red and blue sums in each row lies
in `{-1, 0, 1}`. Applying the same definition to the transpose gives equitable
row bicolorings.

The lemmas describe how bicolorings behave under reindexing and restriction.
They also identify equitable row bicolorings with assignments of signs to rows
whose signed column sums lie in `{-1, 0, 1}`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.2.
-/

open scoped BigOperators

@[expose] public section

variable {m n : Type*}

/-- The rowwise difference between the sum of the red columns and the sum of the blue columns of
`A`. -/
def column_bicoloring_difference
    (A : Matrix m n ℤ) (red blue : Finset n) : m → ℤ :=
  fun i ↦ red.sum (fun j ↦ A i j) - blue.sum (fun j ↦ A i j)

/-- Evaluating `column_bicoloring_difference` at a row expands to the defining red-sum minus
blue-sum formula. -/
@[simp] theorem column_bicoloring_difference_apply
    (A : Matrix m n ℤ) (red blue : Finset n) (i : m) :
    column_bicoloring_difference A red blue i =
      red.sum (fun j ↦ A i j) - blue.sum (fun j ↦ A i j) :=
  rfl

variable [Fintype n] [DecidableEq n]

/-- An equitable bicoloring of an integer matrix `A` is a partition of its columns into red and
blue column sets such that, in every row, the sum of the red columns minus the sum of the blue
columns is `0`, `1`, or `-1`. -/
@[mk_iff is_equitable_bicoloring_iff]
structure is_equitable_bicoloring
    (A : Matrix m n ℤ) (red blue : Finset n) : Prop where
  /-- The red and blue column sets are disjoint. -/
  disjoint : Disjoint red blue
  /-- Every column of `A` is colored either red or blue. -/
  cover : red ∪ blue = Finset.univ
  /-- In each row, the red-column sum minus the blue-column sum is `0`, `1`, or `-1`. -/
  row_balance (i : m) :
    column_bicoloring_difference A red blue i = 0 ∨
      column_bicoloring_difference A red blue i = 1 ∨
      column_bicoloring_difference A red blue i = -1

/-- In an equitable bicoloring, every column is colored either red or blue. -/
theorem is_equitable_bicoloring.mem_red_or_mem_blue
    {A : Matrix m n ℤ} {red blue : Finset n}
    (h : is_equitable_bicoloring A red blue) (j : n) :
    j ∈ red ∨ j ∈ blue := by
  simpa [Finset.mem_union] using congrArg (fun s : Finset n ↦ j ∈ s) h.cover

/-- Exchanging the red and blue column sets preserves equitable bicoloring: every row difference
is negated and therefore remains `0`, `1`, or `-1`. -/
def is_equitable_bicoloring.swap
    {A : Matrix m n ℤ} {red blue : Finset n}
    (h : is_equitable_bicoloring A red blue) : is_equitable_bicoloring A blue red where
  disjoint := h.disjoint.symm
  cover := by rw [Finset.union_comm, h.cover]
  row_balance i := by
    have hneg : column_bicoloring_difference A blue red i =
        -column_bicoloring_difference A red blue i := by
      simp only [column_bicoloring_difference_apply, neg_sub]
    rw [hneg]
    rcases h.row_balance i with hzero | hone | hnegone
    · exact Or.inl (by simp only [hzero, neg_zero])
    · exact Or.inr (Or.inr (by rw [hone]))
    · exact Or.inr (Or.inl (by simp only [hnegone, neg_neg]))

end

@[expose] public section

variable {m n : Type*}

/-- In each column of `A`, the row-bicoloring difference is the sum of the red entries minus
the sum of the blue entries. -/
abbrev row_bicoloring_difference
    (A : Matrix m n ℤ) (red blue : Finset m) : n → ℤ :=
  column_bicoloring_difference A.transpose red blue

/-- Evaluating `row_bicoloring_difference` at a column expands to the defining red-sum minus
blue-sum formula. -/
@[simp] theorem row_bicoloring_difference_apply
    (A : Matrix m n ℤ) (red blue : Finset m) (j : n) :
    row_bicoloring_difference A red blue j =
      red.sum (fun i ↦ A i j) - blue.sum (fun i ↦ A i j) :=
  column_bicoloring_difference_apply A.transpose red blue j

variable [Fintype m] [DecidableEq m]

/-- An equitable row-bicoloring of an integral matrix `A` is a partition
of its rows into red and blue row sets such that, in every column, the sum of the red entries
minus the sum of the blue entries is `0`, `1`, or `-1`. -/
abbrev is_equitable_row_bicoloring
    (A : Matrix m n ℤ) (red blue : Finset m) : Prop :=
  is_equitable_bicoloring A.transpose red blue

/-- In an equitable row-bicoloring, the red and blue row sets are disjoint. -/
theorem is_equitable_row_bicoloring.disjoint
    {A : Matrix m n ℤ} {red blue : Finset m} :
    is_equitable_row_bicoloring A red blue → Disjoint red blue
  | h => (show is_equitable_bicoloring A.transpose red blue from h).disjoint

/-- In an equitable row-bicoloring, every row is colored either red or blue. -/
theorem is_equitable_row_bicoloring.cover
    {A : Matrix m n ℤ} {red blue : Finset m} :
    is_equitable_row_bicoloring A red blue → red ∪ blue = Finset.univ
  | h => (show is_equitable_bicoloring A.transpose red blue from h).cover

/-- In an equitable row-bicoloring, each column difference is `0`, `1`, or `-1`. -/
theorem is_equitable_row_bicoloring.column_balance
    {A : Matrix m n ℤ} {red blue : Finset m}
    (h : is_equitable_row_bicoloring A red blue) (j : n) :
    row_bicoloring_difference A red blue j = 0 ∨
      row_bicoloring_difference A red blue j = 1 ∨
      row_bicoloring_difference A red blue j = -1 := by
  simpa [row_bicoloring_difference] using
    (show
        column_bicoloring_difference A.transpose red blue j = 0 ∨
          column_bicoloring_difference A.transpose red blue j = 1 ∨
            column_bicoloring_difference A.transpose red blue j = -1
      from (show is_equitable_bicoloring A.transpose red blue from h).row_balance j)

/-- A row bicoloring is equitable if and only if the red and blue sets are disjoint, cover
all rows, and have red-minus-blue difference `0`, `1`, or `-1` in each column. -/
theorem is_equitable_row_bicoloring_iff
    {A : Matrix m n ℤ} {red blue : Finset m} :
    is_equitable_row_bicoloring A red blue ↔
      Disjoint red blue ∧
        red ∪ blue = Finset.univ ∧
          ∀ j : n,
            row_bicoloring_difference A red blue j = 0 ∨
              row_bicoloring_difference A red blue j = 1 ∨
                row_bicoloring_difference A red blue j = -1 := by
  simpa [is_equitable_row_bicoloring, row_bicoloring_difference] using
    (is_equitable_bicoloring_iff A.transpose red blue)

/-- In an equitable row-bicoloring, every row is colored either red or blue. -/
theorem is_equitable_row_bicoloring.mem_red_or_mem_blue
    {A : Matrix m n ℤ} {red blue : Finset m}
    (h : is_equitable_row_bicoloring A red blue) (i : m) :
    i ∈ red ∨ i ∈ blue :=
  is_equitable_bicoloring.mem_red_or_mem_blue
    (show is_equitable_bicoloring A.transpose red blue from h) i

end
