/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Hamming norm of a matrix

The Hamming norm of a finite matrix counts the nonzero entries, using row–column
pairs as indices. `Matrix.hammingNorm_eq_sum_col` groups this count by the
column index and expresses it as the sum of the column Hamming norms.
-/

public section

open scoped BigOperators

universe u v w

namespace Matrix

/-- The Hamming norm is the sum of the natural-valued indicators of the nonzero entries. -/
private lemma hammingNorm_eq_sum_indicator {ι : Type u} {α : Type w}
    [Fintype ι] [Zero α] [DecidableEq α] (entries : ι → α) :
    hammingNorm entries = ∑ index, (if entries index ≠ 0 then 1 else 0 : ℕ) := by
  -- Turn the cardinality of the nonzero filter into an indicator sum.
  exact Finset.natCast_card_filter (fun index ↦ entries index ≠ 0) Finset.univ

/-- For a finite matrix, the Hamming norm of the entries indexed by row-column pairs
is the sum of the Hamming norms of its columns. -/
theorem hammingNorm_eq_sum_col {row : Type u} {col : Type v} {α : Type w}
    [Fintype row] [Fintype col] [Zero α] [DecidableEq α] (A : Matrix row col α) :
    hammingNorm (fun p : row × col ↦ A p.1 p.2) = ∑ j, hammingNorm (A.col j) := calc
  -- Count each nonzero entry once on the product index type.
  hammingNorm (fun entry : row × col ↦ A entry.1 entry.2) =
      ∑ entry : row × col, (if A entry.1 entry.2 ≠ 0 then 1 else 0 : ℕ) :=
    hammingNorm_eq_sum_indicator _
  -- Group the same indicators by their column index.
  _ = ∑ column : col, ∑ index : row, (if A index column ≠ 0 then 1 else 0 : ℕ) :=
    Fintype.sum_prod_type_right _
  -- Each inner sum is the Hamming norm of that column.
  _ = ∑ column, hammingNorm (A.col column) := by
    refine Finset.sum_congr rfl ?_
    intro column _
    rw [Matrix.col_apply']
    exact (hammingNorm_eq_sum_indicator _).symm

end Matrix
