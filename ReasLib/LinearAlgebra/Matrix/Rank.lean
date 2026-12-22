/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix rank and homogeneous systems

Over a field, full column rank is equivalent to injectivity of matrix-vector
multiplication and to linear independence of the columns. The dimension of the
homogeneous solution space is the number of columns minus the rank, and deleting
zero rows preserves rank. For real matrices, independent rows allow a choice of
columns forming an invertible square submatrix. In the square case, independent
rows annihilate only the zero vector.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 3 and 4.
-/

public section

namespace Matrix

/-- A matrix over a field has rank zero precisely when all its columns vanish. -/
theorem rank_eq_zero_iff {K ι κ : Type*} [Field K] [Fintype κ] {A : Matrix ι κ K} :
    A.rank = 0 ↔ A = 0 := by
  rw [rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  classical
  rw [← Matrix.toLin'_apply', map_eq_zero_iff _ Matrix.toLin'.injective]

/-- Multiplication by a matrix over a field is injective on column vectors exactly when
the matrix has full column rank. -/
theorem mulVec_injective_iff_rank_eq_card {K ι κ : Type*} [Field K] [Fintype κ]
    (A : Matrix ι κ K) : Function.Injective A.mulVec ↔ A.rank = Fintype.card κ := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_cols]
  exact eq_comm

/-- A finite matrix has linearly independent columns exactly
when the number of columns equals its rank. -/
lemma linearIndependent_col_iff_card_eq_rank {R : Type*} [Field R] {m n : Type*} [Fintype n]
    (A : Matrix m n R) :
    LinearIndependent R A.col ↔ Fintype.card n = A.rank := by
  -- Rewrite column independence into the standard finrank-of-span formula once and for all.
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols, Set.finrank]

/-- Deleting rows that are identically zero outside a chosen set
does not change the matrix rank. -/
lemma rank_submatrix_rows_eq_of_zero_outside {K : Type*} [Field K] {m n : Type*}
    [Finite m] [Fintype n] (A : Matrix m n K) (S : Set m)
    (hzero : ∀ i, i ∉ S → A.row i = 0) :
    (A.submatrix (Subtype.val : ↥S → m) id).rank = A.rank := by
  have hspan_eq :
      Submodule.span K (Set.range (A.submatrix (Subtype.val : ↥S → m) id).row) =
        Submodule.span K (Set.range A.row) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.1, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ S
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · have hrow_zero : A.row i = 0 := hzero i hi
        simp [hrow_zero]
  -- Once the row spans agree, the two rank computations are literally the same finrank.
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hspan_eq]

end Matrix

universe u v w

variable {K : Type u} {n : Type v} [Field K] [Fintype n]

/-- The dimension of the solution space of `A *ᵥ x = 0` is the number of
columns of `A` minus its rank. -/
theorem finrank_matrix_kernel_eq_card_sub_rank
    {m : Type w} (A : Matrix m n K) :
    Module.finrank K A.mulVecLin.ker = Fintype.card n - A.rank := by
  have h : A.rank + Module.finrank K A.mulVecLin.ker = Fintype.card n := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  omega

/-- For a matrix with columns indexed by `Fin n`, the dimension of the solution
space of `A *ᵥ x = 0` is `n` minus the rank of the matrix. -/
theorem finrank_matrix_kernel_eq_ambient_sub_rank
    {m : Type*} {n : ℕ} (A : Matrix m (Fin n) K) :
    Module.finrank K A.mulVecLin.ker = n - A.rank := by
  simpa only [Fintype.card_fin] using finrank_matrix_kernel_eq_card_sub_rank A

open scoped Matrix

/-- If a real submodule is the set of solutions to the homogeneous equation `A *ᵥ x = 0`,
its dimension is the number of columns of `A` minus the rank of `A`. -/
theorem Submodule.finrank_of_eq_mulVec_zero_set
    {m n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (hL : (L : Set (Fin n → ℝ)) = {x : Fin n → ℝ | A *ᵥ x = 0}) :
    Module.finrank ℝ L = n - A.rank := by
  have hker : L = LinearMap.ker A.mulVecLin := by
    ext x
    change x ∈ (L : Set (Fin n → ℝ)) ↔ A.mulVecLin x = 0
    rw [hL]
    simp only [Set.mem_ofPred_eq, Matrix.mulVecLin_apply]
  rw [hker]
  simpa using finrank_matrix_kernel_eq_ambient_sub_rank A

namespace Matrix

/- Copyright (c) 2026 Zichen Wang, Zaiwen Wen. Released under Apache 2.0. -/
/-- Full row rank over a field is detected by a nonzero maximal minor. -/
theorem linearIndependent_iff_exists_minor {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    LinearIndependent K A ↔ ∃ e : Fin m ↪ Fin n, (A.submatrix id e).det ≠ 0 := by
  classical
  constructor
  · intro hA
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
    let : Finite κ := Finite.of_injective a ha
    let : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = m := by
      rw [← finrank_span_eq_card hli, hspan, ← A.rank_eq_finrank_span_cols]
      simpa using hA.rank_matrix
    let e : Fin m ↪ Fin n :=
      (Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans ⟨a, ha⟩
    refine ⟨e, ?_⟩
    have hcol : LinearIndependent K (A.submatrix id e).col := by
      change LinearIndependent K ((A.col ∘ a) ∘ (Fintype.equivFinOfCardEq hcard).symm)
      exact hli.comp _ (Equiv.injective _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hcol)).ne_zero
  · rintro ⟨e, he⟩
    apply LinearIndependent.of_comp (LinearMap.funLeft K K e)
    exact Matrix.linearIndependent_rows_of_det_ne_zero he

/-- A full-row-rank matrix contains an invertible square submatrix on
some choice of columns. -/
lemma exists_isUnit_column_submatrix_of_row_independent
    {r : ℕ} {c : Type*} [Fintype c]
    (N : Matrix (Fin r) c ℝ)
    (hrows : LinearIndependent ℝ N.row) :
    ∃ J : Fin r ↪ c, IsUnit (N.submatrix id J) := by
  let colSpace : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ (Set.range N.col)
  have hrank : N.rank = r := by
    simpa using LinearIndependent.rank_matrix hrows
  have hcol_finrank : Module.finrank ℝ colSpace = r := by
    calc
      Module.finrank ℝ colSpace = N.rank := by
        simpa [colSpace] using (Matrix.rank_eq_finrank_span_cols (A := N)).symm
      _ = r := hrank
  obtain ⟨cols, hcols_mem, hcols_span, hcols_linear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range N.col)
  let e : Fin (Module.finrank ℝ colSpace) ≃ Fin r :=
    Fintype.equivOfCardEq (by simp [hcol_finrank])
  let picked : Fin r → c := fun i ↦ Classical.choose (hcols_mem (e.symm i))
  have hpicked_eq : ∀ i : Fin r, N.col (picked i) = cols (e.symm i) := by
    intro i
    exact Classical.choose_spec (hcols_mem (e.symm i))
  have hpicked_linear : LinearIndependent ℝ (fun i : Fin r ↦ N.col (picked i)) := by
    -- Reindex the selected spanning columns to `Fin r`, then rewrite them back to actual columns
    -- of `N`.
    have hcols_reindexed : LinearIndependent ℝ (fun i : Fin r ↦ cols (e.symm i)) := by
      exact (linearIndependent_equiv e.symm).2 hcols_linear
    have hEq :
        (fun i : Fin r ↦ N.col (picked i)) = fun i : Fin r ↦ cols (e.symm i) := by
      funext i
      exact hpicked_eq i
    exact hEq ▸ hcols_reindexed
  have hpicked_injective : Function.Injective picked := by
    intro i j hij
    apply hpicked_linear.injective
    simp [hij]
  let J : Fin r ↪ c := ⟨picked, hpicked_injective⟩
  have hsub_cols : LinearIndependent ℝ (N.submatrix id J).col := by
    -- The chosen square submatrix has exactly the selected independent columns.
    change LinearIndependent ℝ (fun i : Fin r ↦ N.col (picked i))
    exact hpicked_linear
  exact ⟨J, (linearIndependent_col_iff_isUnit).1 hsub_cols⟩

/-- `n` linearly independent rows of `ℝ^n` annihilate only the zero
vector. -/
lemma eq_zero_of_independent_rows_annihilate
    {n : ℕ}
    {rows : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ}
    (hrows : LinearIndependent ℝ rows)
    (hann : ∀ i : Fin n, rows i ⬝ᵥ x = 0) :
    x = 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := rows
  have hunit : IsUnit A := linearIndependent_row_iff_isUnit.mp hrows
  apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
  rw [Matrix.mulVec_zero]
  funext i
  exact hann i

end Matrix
