/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.DirectedIncidence
public import ReasLib.LinearAlgebra.Matrix.SparseColumnBicoloring
import all ReasLib.LinearAlgebra.Matrix.DirectedIncidence

/-!
# Total unimodularity of directed incidence matrices

The signed integer incidence matrix associated with head and tail maps has
entries in `{0, 1, -1}`. Every square submatrix has the same entry restriction
and at most two nonzero entries in each column. The sum of a restricted column
is the indicator of the head being selected minus the indicator of the tail
being selected. Thus coloring all selected rows red meets the equitable
row-bicoloring criterion, and every square minor is zero or a signed unit.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Section 4.3.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

variable {V A : Type}

/-- The integer directed incidence matrix has entries in `{0, 1, -1}`. -/
theorem digraphIncidence_hasZeroOneNegOneEntries
    (tail head : A → V) :
    HasZeroOneNegOneEntries (digraph_incidence_matrix ℤ tail head) := by
  rw [hasZeroOneNegOneEntries_iff]
  intro v a
  by_cases hhead : v = head a
  · by_cases htail : v = tail a
    · left
      have hloop : head a = tail a := hhead.symm.trans htail
      simp [digraph_incidence_matrix, hhead, hloop]
    · right
      left
      have hne : tail a ≠ head a := fun h ↦ htail (hhead.trans h.symm)
      simpa [hhead] using digraph_incidence_matrix_head ℤ tail head a hne
  · by_cases htail : v = tail a
    · right
      right
      have hne : tail a ≠ head a := fun h ↦ hhead (htail.trans h)
      simpa [htail] using digraph_incidence_matrix_tail ℤ tail head a hne
    · left
      simpa using
        digraph_incidence_matrix_eq_zero_of_ne_endpoints ℤ tail head htail hhead

/-- A nonzero entry of a directed incidence submatrix occurs at an endpoint of its arc. -/
private lemma digraphIncidence_submatrix_nonzero_eq_head_or_tail
    (tail head : A → V)
    {k : ℕ} {f : Fin k → V} {g : Fin k → A} {i j : Fin k}
    (hij :
      ((digraph_incidence_matrix ℤ tail head).submatrix f g) i j ≠ 0) :
    f i = head (g j) ∨ f i = tail (g j) := by
  by_cases hhead : f i = head (g j)
  · exact Or.inl hhead
  · by_cases htail : f i = tail (g j)
    · exact Or.inr htail
    · exact (hij (digraph_incidence_matrix_eq_zero_of_ne_endpoints ℤ tail head htail hhead)).elim

/-- With injective row selection, each column of a square directed incidence submatrix
has at most two nonzero entries. -/
private lemma digraphIncidence_submatrix_colSupport_le_two
    (tail head : A → V)
    {k : ℕ} {f : Fin k → V} {g : Fin k → A}
    (hf : Function.Injective f) :
    Matrix.HasAtMostTwoNonzeroEntriesPerColumn ((digraph_incidence_matrix ℤ tail head).submatrix f g) := by
  classical
  intro j
  let s : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ ((digraph_incidence_matrix ℤ tail head).submatrix f g) i j ≠ 0
  have hs :
      s.image f ⊆ ({tail (g j), head (g j)} : Finset V) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rcases digraphIncidence_submatrix_nonzero_eq_head_or_tail tail head
        (Finset.mem_filter.mp hi).2 with h | h
    · simp [h]
    · simp [h]
  calc
    s.card = (s.image f).card := by
      symm
      exact Finset.card_image_of_injective s hf
    _ ≤ ({tail (g j), head (g j)} : Finset V).card := Finset.card_le_card hs
    _ ≤ 2 := by
      have hcard :
          ({tail (g j), head (g j)} : Finset V).card = 1 ∨
            ({tail (g j), head (g j)} : Finset V).card = 2 :=
        Finset.card_pair_eq_one_or_two
      omega

/-- Coloring every row red and no row blue is equitable on a square directed incidence
submatrix with injective row selection. -/
private lemma digraphIncidence_submatrix_allRed_equitable
    (tail head : A → V)
    {k : ℕ} {f : Fin k → V} {g : Fin k → A}
    (hf : Function.Injective f) :
    is_equitable_row_bicoloring
      ((digraph_incidence_matrix ℤ tail head).submatrix f g) Finset.univ ∅ := by
  classical
  rw [is_equitable_row_bicoloring_iff]
  refine ⟨Finset.disjoint_empty_right _, by simp, ?_⟩
  intro j
  rw [row_bicoloring_difference_apply, Finset.sum_empty, sub_zero]
  have hsum :
      (∑ i, ((digraph_incidence_matrix ℤ tail head).submatrix f g) i j) =
        (Finset.univ.image f).sum (fun v ↦ digraph_incidence_matrix ℤ tail head v (g j)) := by
    symm
    exact Finset.sum_image hf.injOn
  have hvalue :
    ∑ i, ((digraph_incidence_matrix ℤ tail head).submatrix f g) i j
        = (Finset.univ.image f).sum (fun v ↦ digraph_incidence_matrix ℤ tail head v (g j)) := hsum
  have hdiff :
      ∑ i, ((digraph_incidence_matrix ℤ tail head).submatrix f g) i j
        = (if head (g j) ∈ Finset.univ.image f then (1 : ℤ) else 0) -
            (if tail (g j) ∈ Finset.univ.image f then 1 else 0) := by
    exact hvalue.trans (by simp [digraph_incidence_matrix, Finset.sum_sub_distrib])
  rw [hdiff]
  by_cases hhead : head (g j) ∈ Finset.univ.image f <;>
    by_cases htail : tail (g j) ∈ Finset.univ.image f <;>
    simp [hhead, htail]

/-- The signed integer incidence matrix of any pair of tail and head maps is totally
unimodular. -/
theorem digraphIncidence_isTotallyUnimodular
    (tail head : A → V) :
    (digraph_incidence_matrix ℤ tail head).IsTotallyUnimodular := by
  unfold Matrix.IsTotallyUnimodular
  intro k f g hf hg
  let B : Matrix (Fin k) (Fin k) ℤ := (digraph_incidence_matrix ℤ tail head).submatrix f g
  have hB01 : HasZeroOneNegOneEntries B := by
    dsimp [B]
    exact (digraphIncidence_hasZeroOneNegOneEntries tail head).submatrix f g
  have hBcol : Matrix.HasAtMostTwoNonzeroEntriesPerColumn B := by
    dsimp [B]
    exact digraphIncidence_submatrix_colSupport_le_two tail head hf
  have hBcolor : ∃ red blue : Finset (Fin k), is_equitable_row_bicoloring B red blue := by
    refine ⟨Finset.univ, ∅, ?_⟩
    dsimp [B]
    exact digraphIncidence_submatrix_allRed_equitable tail head hf
  have hBTU : B.IsTotallyUnimodular :=
    (Matrix.isTotallyUnimodular_iff_equitableRowBicoloring_of_colSupport_le_two
      B hB01 hBcol).2 hBcolor
  simpa [B] using ((Matrix.isTotallyUnimodular_iff B).1 hBTU) k id id

end Matrix

end
