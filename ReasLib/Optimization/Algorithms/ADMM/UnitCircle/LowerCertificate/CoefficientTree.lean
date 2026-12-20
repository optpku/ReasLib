/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Tree.ElementLookup
public import Mathlib.Data.Int.Notation
import Mathlib.Tactic.SplitIfs

/-!
# Tree lookup for determinant coefficients

A coefficient row pairs an integer lookup tree with its declared size. A valid
row that flattens to a coefficient list gives the same coefficient at every index
as list lookup with zero beyond the end. The same agreement holds after selecting
a row from two trees whose branch splits and corresponding rows match.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

/-- An integer coefficient row with a declared size and a tree of coefficient values. -/
structure CoefficientRow where
  size : ℕ
  values : LookupTree ℤ

/-- Look up the coefficient in the tree below the declared size, and return zero
at any index at or above that size. -/
def CoefficientRow.coefficient (row : CoefficientRow) (j : ℕ) : ℤ :=
  if j < row.size then row.values.get j else 0

/-- A row represents a list when its tree is valid, its flattened values are the
list, and its declared size is the list length. -/
def RowRepresents (row : CoefficientRow) (p : List ℤ) : Prop :=
  row.values.validElements ∧ row.values.flattenElements = p ∧ row.size = p.length

/-- A row representing a list agrees at every index with list lookup using zero
as the fallback. -/
theorem CoefficientRow.coefficient_eq_getD (row : CoefficientRow) (p : List ℤ)
    (h : RowRepresents row p) (j : ℕ) : row.coefficient j = p.getD j 0 := by
  unfold CoefficientRow.coefficient
  by_cases hj : j < row.size
  · rw [ite_eq_left hj, LookupTree.get_eq_getD_flattenElements row.values h.1 j
      (by rw [h.2.1, ← h.2.2]; exact hj), h.2.1]
  · rw [ite_eq_right hj]
    exact (List.getD_eq_default p 0 (by rw [← h.2.2]; omega)).symm

/-- Two trees represent the same rows when corresponding leaves satisfy
`RowRepresents` and corresponding nodes have the same split. -/
inductive RowsRepresent : LookupTree CoefficientRow → LookupTree (List ℤ) → Prop
  | leaf (row : CoefficientRow) (p : List ℤ) (h : RowRepresents row p) :
      RowsRepresent (.leaf row) (.leaf p)
  | node (split : ℕ) {rowsL rowsR : LookupTree CoefficientRow}
      {sourceL sourceR : LookupTree (List ℤ)}
      (hL : RowsRepresent rowsL sourceL) (hR : RowsRepresent rowsR sourceR) :
      RowsRepresent (.node split rowsL rowsR) (.node split sourceL sourceR)

/-- In trees related by `RowsRepresent`, routing by any row index and then looking up
a coefficient agrees with routing to the corresponding list and indexing it with
zero as the fallback. -/
theorem rowLookup_correct {rows : LookupTree CoefficientRow}
    {source : LookupTree (List ℤ)} (h : RowsRepresent rows source) (i j : ℕ) :
    (rows.get i).coefficient j = (source.get i).getD j 0 := by
  induction h generalizing i with
  | leaf row p h => exact row.coefficient_eq_getD p h j
  | node split hL hR ihL ihR =>
    simp only [LookupTree.get]
    split_ifs with hi
    · exact ihL i
    · exact ihR (i - split)

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
