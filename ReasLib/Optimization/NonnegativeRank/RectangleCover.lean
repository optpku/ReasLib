/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.RectangleCover
public import ReasLib.Optimization.NonnegativeRank

/-!
# Rectangle covers from nonnegative factorizations

The support of a product of two nonnegative matrices is the union of
rectangles formed by the corresponding column and row supports. Each
nonempty rectangle contributes one member of a cover. Applying this
construction to a minimal factorization bounds the rectangle covering
number of a finite nonnegative matrix by its nonnegative rank.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.10.1.
-/

public section

open scoped Matrix NonnegativeRankNotation

universe u v w

/-- The support of a product of entrywise nonnegative real matrices is the union,
over the common index, of the products of the corresponding column and row supports. -/
private theorem matrix_support_mul_eq_iUnion_prod_of_nonnegative
    {m : Type u} {n : Type v} {k : Type w} [Fintype k]
    (F : Matrix m k ℝ) (W : Matrix k n ℝ)
    (hF : 0 ≤ F) (hW : 0 ≤ W) :
    matrix_support (F * W) =
      ⋃ h, ({i | F i h ≠ 0} : Set m).prod ({j | W h j ≠ 0} : Set n) := by
  ext p
  rcases p with ⟨i, j⟩
  rw [mem_matrix_support_iff, Matrix.mul_apply]
  constructor
  · -- A nonzero sum has a nonzero summand, which supplies one rectangular support.
    intro hsum
    obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    exact (mul_ne_zero_iff.mp hh)
  · -- A selected nonzero summand is positive, while every other summand is nonnegative.
    intro hp
    obtain ⟨h, hFi, hWj⟩ := Set.mem_iUnion.mp hp
    have hterm : 0 < F i h * W h j := by
      exact mul_pos (lt_of_le_of_ne (hF i h) (Ne.symm hFi))
        (lt_of_le_of_ne (hW h j) (Ne.symm hWj))
    exact ne_of_gt ((Finset.sum_pos_iff_of_nonneg
      (fun q _ ↦ mul_nonneg (hF i q) (hW q j))).2
      ⟨h, Finset.mem_univ h, hterm⟩)

/-- If a matrix support is the union of a finite family of products of row and column sets,
its rectangle covering number is at most the size of the family. The factors may be empty. -/
private theorem rectangle_covering_number_le_iUnion_prod
    {m : Type u} {n : Type v} {α : Type w}
    [Finite m] [Finite n] [Zero α] [One α] [NeZero (1 : α)]
    {k : Type*} [Fintype k]
    (S : Matrix m n α) (I : k → Set m) (J : k → Set n)
    (hSupport : matrix_support S = ⋃ h, (I h).prod (J h)) :
    rectangle_covering_number S ≤ Fintype.card k := by
  classical
  let T : Type _ := {h : k // (I h).Nonempty ∧ (J h).Nonempty}
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let R : Fin (Fintype.card T) → Matrix m n α := fun t ↦
    rectangle_indicator (I (eT.symm t).1) (J (eT.symm t).1)
  have hR : is_rectangle_cover S R := by
    refine (is_rectangle_cover_iff).mpr ⟨?_, ?_⟩
    · -- Filtering to `T` ensures that every retained product is a genuine rectangle.
      intro t
      exact rectangle_indicator_is_rectangle_matrix (eT.symm t).2.1 (eT.symm t).2.2
    · -- Reindexing the active products preserves exactly the original support union.
      ext p
      rcases p with ⟨i, j⟩
      constructor
      · intro hp
        rw [hSupport] at hp
        obtain ⟨h, hi, hj⟩ := Set.mem_iUnion.mp hp
        let t : T := ⟨h, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
        refine Set.mem_iUnion.mpr ⟨eT t, ?_⟩
        have hpProd : (i, j) ∈ (I h).prod (J h) := ⟨hi, hj⟩
        simp only [R, matrix_support_rectangle_indicator, eT.symm_apply_apply]
        exact hpProd
      · intro hp
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hp
        rw [hSupport]
        refine Set.mem_iUnion.mpr ⟨(eT.symm t).1, ?_⟩
        simp only [R, matrix_support_rectangle_indicator] at ht
        exact ht
  -- The active-index subtype has cardinality no larger than the original index type.
  calc
    rectangle_covering_number S ≤ Fintype.card T := rectangle_covering_number_le hR
    _ ≤ Fintype.card k := by
      simpa [T] using
        (Fintype.card_subtype_le (fun h : k ↦ (I h).Nonempty ∧ (J h).Nonempty))

/-- A finite nonnegative real matrix has rectangle covering number at most its nonnegative rank. -/
theorem rectangle_covering_number_le_nonnegative_rank
    {m : Type u} {n : Type v} [Finite m] [Finite n]
    (S : Matrix.Nonnegative m n ℝ) :
    rectangle_covering_number (S : Matrix m n ℝ) ≤ rank₊ S := by
  -- A minimal nonnegative factorization controls the support by rank-many products.
  obtain ⟨F, W, hF, hW, hS⟩ :=
    (has_nonnegative_rank_factorization_iff.mp (nonnegative_rank_isLeast S).1)
  have hSupport :
      matrix_support (S : Matrix m n ℝ) =
        ⋃ h, ({i | F i h ≠ 0} : Set m).prod ({j | W h j ≠ 0} : Set n) := by
    calc
      matrix_support (S : Matrix m n ℝ) = matrix_support (F * W) :=
        congrArg matrix_support hS
      _ = ⋃ h, ({i | F i h ≠ 0} : Set m).prod ({j | W h j ≠ 0} : Set n) :=
        matrix_support_mul_eq_iUnion_prod_of_nonnegative F W hF hW
  have hcover := rectangle_covering_number_le_iUnion_prod
    (S : Matrix m n ℝ) (fun h ↦ {i | F i h ≠ 0}) (fun h ↦ {j | W h j ≠ 0}) hSupport
  simpa only [Fintype.card_fin] using hcover
