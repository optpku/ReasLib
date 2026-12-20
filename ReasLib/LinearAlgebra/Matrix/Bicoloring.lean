/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.MkIffOfInductiveProp
import Mathlib.Tactic.Ring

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

/-- The same red and blue sets give an equitable column bicoloring on the selected columns
of the transpose if and only if they give an equitable row bicoloring on the original
selected rows. -/
public theorem Matrix.equitableRowBicoloring_submatrix_transpose_iff.{u, v, w}
    {m : Type u} {n : Type v} {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix m n ℤ) (row : ι ↪ m) (red blue : Finset ι) :
    is_equitable_bicoloring (A.transpose.submatrix id row) red blue ↔
      is_equitable_row_bicoloring (A.submatrix row id) red blue := by
  rw [is_equitable_row_bicoloring, Matrix.transpose_submatrix]

/-- Restricting the rows of a matrix preserves an equitable
bicoloring on its columns. -/
public theorem is_equitable_bicoloring.submatrixRows
    {α : Type*} {A : Matrix m n ℤ} [Fintype n] [DecidableEq n]
    {red blue : Finset n} (h : is_equitable_bicoloring A red blue) (row : α → m) :
    is_equitable_bicoloring (A.submatrix row id) red blue := by
  -- Unfold the predicate so the row-balance field can be checked rowwise after restriction.
  rw [is_equitable_bicoloring_iff] at h ⊢
  rcases h with ⟨hDisj, hCover, hBalance⟩
  refine ⟨hDisj, hCover, ?_⟩
  intro i
  simpa [column_bicoloring_difference, Matrix.submatrix_apply] using hBalance (row i)

/-- Reindexing columns by an equivalence and transporting both color sets along it preserves
the red-minus-blue sum in each row. -/
public theorem Matrix.columnBicoloringDifference_reindexColumns
    {κ ι ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (B : Matrix ν κ ℤ)
    (e : ι ≃ κ)
    (red blue : Finset κ)
    (i : ν) :
    column_bicoloring_difference
        (Matrix.reindex (Equiv.refl _) e.symm B)
        (red.map e.symm.toEmbedding)
        (blue.map e.symm.toEmbedding)
        i =
      column_bicoloring_difference B red blue i := by
  -- Both transported sums are just the original sums rewritten along the column equivalence.
  rw [column_bicoloring_difference_apply, column_bicoloring_difference_apply]
  simp [Matrix.reindex_apply, Finset.sum_map]

/-- An equitable bicoloring transports across a column reindexing
equivalence. -/
public theorem is_equitable_bicoloring.reindexColumns
    {κ ι ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (B : Matrix ν κ ℤ)
    (e : ι ≃ κ)
    (red blue : Finset κ)
    (hColor : is_equitable_bicoloring B red blue) :
    is_equitable_bicoloring
        (Matrix.reindex (Equiv.refl _) e.symm B)
        (red.map e.symm.toEmbedding)
        (blue.map e.symm.toEmbedding) := by
  -- Transport disjointness, coverage, and each row-balance field along the same column
  -- equivalence.
  rw [is_equitable_bicoloring_iff] at hColor ⊢
  rcases hColor with ⟨hDisj, hCover, hBalance⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.disjoint_map e.symm.toEmbedding).2 hDisj
  · calc
      red.map e.symm.toEmbedding ∪ blue.map e.symm.toEmbedding
          = (red ∪ blue).map e.symm.toEmbedding := by
              rw [Finset.map_union]
      _ = Finset.univ.map e.symm.toEmbedding := by rw [hCover]
      _ = Finset.univ := Finset.map_univ_equiv e.symm
  · intro i
    rw [Matrix.columnBicoloringDifference_reindexColumns B e red blue i]
    exact hBalance i

namespace Matrix

public section

universe v

variable {n : Type v}

/-- The Boolean `±1` signing induced by a red/blue partition computes the
row-bicoloring difference. -/
lemma boolean_signed_sum_eq_row_bicoloring_difference
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (B : Matrix ι κ ℤ) {red blue : Finset ι}
    (hDisj : Disjoint red blue) (hCover : red ∪ blue = Finset.univ) :
    ∀ j,
      (∑ i, (if i ∈ red then (1 : ℤ) else -1) * B i j) =
        row_bicoloring_difference B red blue j := by
  -- Split the universal row sum along the red/blue partition and simplify each side separately.
  intro j
  calc
    (∑ i, (if i ∈ red then (1 : ℤ) else -1) * B i j)
        = (red ∪ blue).sum (fun i ↦ (if i ∈ red then (1 : ℤ) else -1) * B i j) := by
            rw [hCover]
    _ = red.sum (fun i ↦ (if i ∈ red then (1 : ℤ) else -1) * B i j) +
          blue.sum (fun i ↦ (if i ∈ red then (1 : ℤ) else -1) * B i j) := by
            rw [Finset.sum_union hDisj]
    _ = red.sum (fun i ↦ B i j) + blue.sum (fun i ↦ -B i j) := by
          -- On red rows the sign is `+1`, while disjointness forces blue rows to contribute `-1`.
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro i hi
            simp [hi]
          · refine Finset.sum_congr rfl ?_
            intro i hi
            have hNotRed : i ∉ red := fun hiRed ↦ Finset.disjoint_left.mp hDisj hiRed hi
            simp [hNotRed]
    _ = red.sum (fun i ↦ B i j) - blue.sum (fun i ↦ B i j) := by
          rw [show blue.sum (fun i ↦ -B i j) = -(blue.sum (fun i ↦ B i j)) by
            rw [Finset.sum_neg_distrib]]
          ring
    _ = row_bicoloring_difference B red blue j := by
          rw [row_bicoloring_difference_apply]

/-- Row-bicoloring differences are invariant under row reindexing. -/
lemma rowBicoloringDifference_reindexRows
    {ι κ : Type*}
    (B : Matrix κ n ℤ) (e : ι ≃ κ) (red blue : Finset ι) (j : n) :
    row_bicoloring_difference (B.reindex e.symm (Equiv.refl n)) red blue j =
      row_bicoloring_difference B (red.map e.toEmbedding) (blue.map e.toEmbedding) j := by
  -- Both transported row sums are the original sums rewritten along the row equivalence.
  rw [row_bicoloring_difference_apply, row_bicoloring_difference_apply]
  simp [Matrix.reindex_apply, Finset.sum_map]

/-- An equitable row-bicoloring transports across a row reindexing
equivalence. -/
lemma equitableRowBicoloring_reindexRows
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix κ n ℤ) (e : ι ≃ κ) {red blue : Finset ι}
    (hColor : is_equitable_row_bicoloring (B.reindex e.symm (Equiv.refl n)) red blue) :
    is_equitable_row_bicoloring B (red.map e.toEmbedding) (blue.map e.toEmbedding) := by
  -- Unfold the predicate so disjointness, coverage, and each column balance transport separately.
  rw [is_equitable_row_bicoloring_iff] at hColor ⊢
  rcases hColor with ⟨hDisj, hCover, hBalance⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.disjoint_map e.toEmbedding).2 hDisj
  · calc
      red.map e.toEmbedding ∪ blue.map e.toEmbedding
          = (red ∪ blue).map e.toEmbedding := by
              rw [Finset.map_union]
      _ = Finset.univ.map e.toEmbedding := by rw [hCover]
      _ = Finset.univ := Finset.map_univ_equiv e
  · intro j
    -- The column-balance condition is exactly the reindexed difference identity above.
    rw [← rowBicoloringDifference_reindexRows B e red blue j]
    exact hBalance j

/-- Existence of an equitable row-bicoloring is invariant under a row
reindexing equivalence. -/
lemma exists_equitableRowBicoloring_reindexRows_iff
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix κ n ℤ) (e : ι ≃ κ) :
    (∃ red blue : Finset ι,
      is_equitable_row_bicoloring (B.reindex e.symm (Equiv.refl n)) red blue) ↔
      ∃ red blue : Finset κ, is_equitable_row_bicoloring B red blue := by
  constructor
  · rintro ⟨red, blue, hColor⟩
    -- Map a coloring of the reindexed matrix forward along the row equivalence.
    exact
      ⟨red.map e.toEmbedding, blue.map e.toEmbedding,
        equitableRowBicoloring_reindexRows B e hColor⟩
  · rintro ⟨red, blue, hColor⟩
    let B' : Matrix ι n ℤ := B.reindex e.symm (Equiv.refl n)
    have hColor' :
        is_equitable_row_bicoloring (B'.reindex e (Equiv.refl n)) red blue := by
      -- Reindexing `B'` back along the inverse equivalence recovers `B`.
      simpa [B', Matrix.reindex_apply] using hColor
    refine ⟨red.map e.symm.toEmbedding, blue.map e.symm.toEmbedding, ?_⟩
    -- Now transport the recovered coloring forward to the once-reindexed matrix.
    exact equitableRowBicoloring_reindexRows B' e.symm hColor'

/-- Equitable row-bicolorings are equivalent to Boolean `±1` row-signings
whose signed column sums lie in `{0, 1, -1}`. -/
lemma equitable_row_bicoloring_iff_exists_row_signing
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (B : Matrix ι κ ℤ) :
    (∃ red blue : Finset ι, is_equitable_row_bicoloring B red blue) ↔
      ∃ s : ι → Bool,
        ∀ j,
          (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = 0 ∨
            (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = 1 ∨
              (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = -1 := by
  constructor
  · rintro ⟨red, blue, hColor⟩
    rcases (is_equitable_row_bicoloring_iff.1 hColor) with ⟨hDisj, hCover, hBalance⟩
    refine ⟨fun i ↦ i ∈ red, ?_⟩
    intro j
    -- Rewrite the signed column sum back to the row-bicoloring difference from the equitable
    -- partition, then reuse the balance clause already present in `hColor`.
    have hRewrite :
        (∑ i, (if i ∈ red then (1 : ℤ) else -1) * B i j) =
          row_bicoloring_difference B red blue j :=
      boolean_signed_sum_eq_row_bicoloring_difference B hDisj hCover j
    have hRewrite' :
        (∑ i, if i ∈ red then B i j else -B i j) =
          row_bicoloring_difference B red blue j := by
      simpa using hRewrite
    simpa [hRewrite'] using hBalance j
  · rintro ⟨s, hSigned⟩
    let red : Finset ι := Finset.univ.filter fun i ↦ s i
    let blue : Finset ι := Finset.univ.filter fun i ↦ ¬ s i
    refine ⟨red, blue, ?_⟩
    rw [is_equitable_row_bicoloring_iff]
    have hDisj : Disjoint red blue := by
      -- The Boolean choice prevents a row from being both red and blue.
      rw [Finset.disjoint_left]
      intro i hiRed hiBlue
      have hs : s i := by simpa [red] using hiRed
      have hns : ¬ s i := by simpa [blue] using hiBlue
      exact hns hs
    have hCover : red ∪ blue = Finset.univ := by
      -- Every row is colored by its Boolean sign.
      ext i
      by_cases hs : s i
      · simp [red, blue, hs]
      · simp [red, blue, hs]
    refine ⟨?_, ?_, ?_⟩
    · exact hDisj
    · exact hCover
    · intro j
      -- Replace the row-bicoloring difference by the Boolean signed sum supplied by `hSigned`.
      have hSignRewrite :
          (∑ i, (if i ∈ red then (1 : ℤ) else -1) * B i j) =
            ∑ i, (if s i then (1 : ℤ) else -1) * B i j := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hs : s i <;> simp [red, hs]
      have hRewrite :
          row_bicoloring_difference B red blue j =
            ∑ i, (if s i then (1 : ℤ) else -1) * B i j := by
        calc
          row_bicoloring_difference B red blue j
              = ∑ i, (if i ∈ red then (1 : ℤ) else -1) * B i j := by
                  symm
                  exact
                    boolean_signed_sum_eq_row_bicoloring_difference B hDisj hCover j
          _ = ∑ i, (if s i then (1 : ℤ) else -1) * B i j := hSignRewrite
      rw [hRewrite]
      exact hSigned j

/-- An equitable row-bicoloring on a fixed matrix can be used directly
as a Boolean `±1` row-signing on that same matrix spelling. -/
lemma exists_row_signing_of_equitable_row_bicoloring
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (B : Matrix ι κ ℤ)
    {red blue : Finset ι}
    (hColor : is_equitable_row_bicoloring B red blue) :
    ∃ s : ι → Bool,
      ∀ j,
        (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = 0 ∨
          (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = 1 ∨
            (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = -1 := by
  -- Repackage the given coloring through the signing equivalence without changing the matrix.
  exact (equitable_row_bicoloring_iff_exists_row_signing B).1 ⟨red, blue, hColor⟩

/-- Complementing every Boolean sign negates the signed column sum. -/
lemma signed_column_sum_compl_eq_neg
    {ι : Type*} [Fintype ι] {κ : Type*}
    (B : Matrix ι κ ℤ) (s : ι → Bool) (j : κ) :
    (∑ i, (if !s i then (1 : ℤ) else -1) * B i j) =
      -∑ i, (if s i then (1 : ℤ) else -1) * B i j := by
  -- Rewrite each complemented term as the negative of the original term and sum.
  calc
    (∑ i, (if !s i then (1 : ℤ) else -1) * B i j)
        = ∑ i, -((if s i then (1 : ℤ) else -1) * B i j) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            cases hs : s i <;> simp [hs]
    _ = -∑ i, (if s i then (1 : ℤ) else -1) * B i j := by
          rw [Finset.sum_neg_distrib]

/-- A signing on a bad row restriction must be unbalanced in some
column. -/
lemma exists_unbalanced_column_of_signing_of_no_equitable_row_bicoloring
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (B : Matrix ι κ ℤ)
    (hBad : ¬ ∃ red blue : Finset ι, is_equitable_row_bicoloring B red blue)
    (s : ι → Bool) :
    ∃ j,
      ¬ ((∑ i, (if s i then (1 : ℤ) else -1) * B i j) = 0 ∨
        (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = 1 ∨
        (∑ i, (if s i then (1 : ℤ) else -1) * B i j) = -1) := by
  -- Otherwise the signing itself would produce an equitable row-bicoloring.
  by_contra hNoColumn
  apply hBad
  refine (equitable_row_bicoloring_iff_exists_row_signing B).2 ?_
  refine ⟨s, ?_⟩
  intro j
  by_contra hj
  exact hNoColumn ⟨j, hj⟩

end

end Matrix
