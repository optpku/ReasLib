/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum

/-!
# Bounds for square subdeterminants

This module studies the maximum absolute determinant of a square submatrix.
For integer matrices the maximum is attained and is at least one, by the empty
minor. Stacking a matrix with its negative preserves the bound. For real
matrices the module also describes the maximum of one and the absolute minors,
and recovers an integer bound when all entries are integral.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 5.1.2 and 5.6.
-/

public section

open scoped BigOperators

namespace Matrix

variable {m n : ℕ}

/-- `IsLargestAbsSubdeterminant A Δ` means that `Δ` is the maximum absolute value of the
determinants of the square submatrices of `A`. -/
@[expose] def IsLargestAbsSubdeterminant
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ) : Prop :=
  (∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      |(A.submatrix rows cols).det| ≤ Δ) ∧
    ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      Δ = |(A.submatrix rows cols).det|

/-- Unfolding `IsLargestAbsSubdeterminant A Δ` gives the stated upper-bound and
attainment conditions on the square subdeterminants of `A`. -/
theorem isLargestAbsSubdeterminant_iff
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ) :
    IsLargestAbsSubdeterminant A Δ ↔
      (∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
        |(A.submatrix rows cols).det| ≤ Δ) ∧
        ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
          Δ = |(A.submatrix rows cols).det| :=
  Iff.rfl

/-- Every square subdeterminant of `A` has absolute value at most `Δ` when
`IsLargestAbsSubdeterminant A Δ` holds. -/
theorem IsLargestAbsSubdeterminant.abs_det_le
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : IsLargestAbsSubdeterminant A Δ)
    {k : ℕ}
    (rows : Fin k ↪ Fin m)
    (cols : Fin k ↪ Fin n) :
    |(A.submatrix rows cols).det| ≤ Δ :=
  hΔ.1 rows cols

/-- If `Δ` is the largest absolute square subdeterminant of `A`, some square
submatrix of `A` has absolute determinant `Δ`. -/
theorem IsLargestAbsSubdeterminant.exists_eq_abs_det
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : IsLargestAbsSubdeterminant A Δ) :
    ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      Δ = |(A.submatrix rows cols).det| :=
  hΔ.2

/-- If `Δ` is the largest absolute square subdeterminant of `A`, then
`Δ` is nonnegative. -/
lemma IsLargestAbsSubdeterminant.nonneg
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : IsLargestAbsSubdeterminant A Δ) :
    0 ≤ Δ := by
  -- Use the attained subdeterminant description and the nonnegativity of absolute values.
  rcases IsLargestAbsSubdeterminant.exists_eq_abs_det A Δ hΔ with
    ⟨k, rows, cols, hdet⟩
  rw [hdet]
  exact abs_nonneg _

/-- The largest absolute square subdeterminant bound is at least `1`
because the empty square submatrix has determinant `1`. -/
lemma IsLargestAbsSubdeterminant.one_le
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : IsLargestAbsSubdeterminant A Δ) :
    1 ≤ Δ := by
  let rows : Fin 0 ↪ Fin m := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  let cols : Fin 0 ↪ Fin n := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  -- Evaluate the universal determinant bound on the `0 × 0` submatrix.
  simpa [rows, cols] using
    IsLargestAbsSubdeterminant.abs_det_le A Δ hΔ rows cols

/-- Selecting rows from `Matrix.fromRows A (-A)` only changes row signs,
unless two selected rows project to the same row of `A`, in which case the determinant vanishes. -/
lemma abs_subdet_le_of_signedRows
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : IsLargestAbsSubdeterminant A Δ)
    {k : ℕ}
    (rows : Fin k ↪ Sum (Fin m) (Fin m))
    (cols : Fin k ↪ Fin n) :
    |(((Matrix.fromRows A (-A)).submatrix rows cols).det)| ≤ Δ := by
  classical
  let baseRow : Fin k → Fin m := fun i ↦ Sum.elim id id (rows i)
  let rowSign : Fin k → ℤ := fun i ↦
    match rows i with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  let baseMatrix : Matrix (Fin k) (Fin k) ℤ := fun i j ↦ A (baseRow i) (cols j)
  have hdecomp :
      ((Matrix.fromRows A (-A)).submatrix rows cols) =
        Matrix.diagonal rowSign * baseMatrix := by
    -- Split the selected signed rows into their underlying row of `A` and the sign carried by the
    -- choice of the top or bottom equality block.
    ext i j
    rcases hrow : rows i with r | r
    · simpa [Matrix.mul_apply, Matrix.diagonal_apply, baseMatrix, baseRow, rowSign, hrow]
    · simpa [Matrix.mul_apply, Matrix.diagonal_apply, baseMatrix, baseRow, rowSign, hrow]
  by_cases hbase_inj : Function.Injective baseRow
  · let rowsA : Fin k ↪ Fin m := ⟨baseRow, hbase_inj⟩
    have hbaseMatrix : baseMatrix = A.submatrix rowsA cols := by
      ext i j
      rfl
    have hdiag_abs : |(Matrix.diagonal rowSign).det| = 1 := by
      -- Every selected row contributes only a factor `1` or `-1` to the determinant.
      have habs : ∀ i : Fin k, |rowSign i| = 1 := by
        intro i
        rcases hrow : rows i with r | r <;> simp [rowSign, hrow]
      calc
        |(Matrix.diagonal rowSign).det| = ∏ i, |rowSign i| := by
          rw [Matrix.det_diagonal, Finset.abs_prod]
        _ = 1 := by simp [habs]
    calc
      |(((Matrix.fromRows A (-A)).submatrix rows cols).det)|
          = |(Matrix.diagonal rowSign).det| * |baseMatrix.det| := by
              rw [hdecomp, Matrix.det_mul, abs_mul]
      _ = |baseMatrix.det| := by rw [hdiag_abs, one_mul]
      _ = |((A.submatrix rowsA cols).det)| := by rw [hbaseMatrix]
      _ ≤ Δ := IsLargestAbsSubdeterminant.abs_det_le A Δ hΔ rowsA cols
  · have hrepeat : ∃ i j : Fin k, i ≠ j ∧ baseRow i = baseRow j := by
      -- If the projected row map is not injective, two selected rows are equal up to sign.
      by_contra hrepeat
      apply hbase_inj
      intro i j hij
      by_contra hij_ne
      exact hrepeat ⟨i, j, hij_ne, hij⟩
    rcases hrepeat with ⟨i, j, hij, hbase_eq⟩
    have hrow_eq : baseMatrix i = baseMatrix j := by
      funext t
      simp [baseMatrix, hbase_eq]
    have hbase_det_zero : baseMatrix.det = 0 :=
      Matrix.det_zero_of_row_eq hij hrow_eq
    have hdet_zero :
        (((Matrix.fromRows A (-A)).submatrix rows cols).det) = 0 := by
      -- Repeated projected rows force the signed minor itself to have determinant zero.
      rw [hdecomp, Matrix.det_mul, hbase_det_zero]
      simp
    simpa [hdet_zero] using IsLargestAbsSubdeterminant.nonneg A Δ hΔ

/-- A common integer upper bound on the absolute square subdeterminants of `A` bounds
an attained largest absolute square subdeterminant of `A`. -/
theorem exists_isLargestAbsSubdeterminant_le
    (A : Matrix (Fin m) (Fin n) ℤ)
    (D : ℤ)
    (hD : ∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      |(A.submatrix rows cols).det| ≤ D) :
    ∃ D' : ℤ, IsLargestAbsSubdeterminant A D' ∧ D' ≤ D := by
  classical
  let Minor := Σ k : Fin (min m n + 1), (Fin k.val ↪ Fin m) × (Fin k.val ↪ Fin n)
  let value (p : Minor) : ℤ := |(A.submatrix p.2.1 p.2.2).det|
  let values := Finset.univ.image value
  have hvalues : values.Nonempty := by
    let rows : Fin 0 ↪ Fin m := ⟨Fin.elim0, fun {i} _ ↦ Fin.elim0 i⟩
    let cols : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun {i} _ ↦ Fin.elim0 i⟩
    let emptyMinor : Minor := ⟨⟨0, Nat.zero_lt_succ _⟩, rows, cols⟩
    exact ⟨value emptyMinor, Finset.mem_image_of_mem value (Finset.mem_univ emptyMinor)⟩
  refine ⟨values.max' hvalues, ⟨?_, ?_⟩, ?_⟩
  · intro k rows cols
    have hkm : k ≤ m := by simpa using Fintype.card_le_of_embedding rows
    have hkn : k ≤ n := by simpa using Fintype.card_le_of_embedding cols
    let p : Minor := ⟨⟨k, Nat.lt_succ_of_le (le_min hkm hkn)⟩, rows, cols⟩
    exact Finset.le_max' values (value p) (Finset.mem_image_of_mem value (Finset.mem_univ p))
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.max'_mem values hvalues)
    exact ⟨p.1.val, p.2.1, p.2.2, hp.symm⟩
  · apply Finset.max'_le
    intro d hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    exact hD p.2.1 p.2.2

end Matrix

section

variable {m nC : ℕ}

/-- `IsLargestAbsSubdeterminantBound A_C Δ` means that `Δ` is the largest among `1`
and the absolute values of all square subdeterminants of `A_C`. -/
@[expose] def IsLargestAbsSubdeterminantBound
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (Δ : ℝ) : Prop :=
  1 ≤ Δ ∧
    (∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
      |(A_C.submatrix rows cols).det| ≤ Δ) ∧
    (Δ = 1 ∨
      ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
        Δ = |(A_C.submatrix rows cols).det|)

namespace IsLargestAbsSubdeterminantBound

/-- `IsLargestAbsSubdeterminantBound A_C Δ` unpacks to the lower bound `1 ≤ Δ`, the
subdeterminant upper bound, and attainment either at `1` or at a square subdeterminant. -/
theorem iff
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (Δ : ℝ) :
    IsLargestAbsSubdeterminantBound A_C Δ ↔
      1 ≤ Δ ∧
        (∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
          |(A_C.submatrix rows cols).det| ≤ Δ) ∧
        (Δ = 1 ∨
          ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
            Δ = |(A_C.submatrix rows cols).det|) :=
  Iff.rfl

/-- The parameter in `IsLargestAbsSubdeterminantBound A_C Δ` is at least `1`. -/
theorem one_le
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {Δ : ℝ}
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ) :
    1 ≤ Δ :=
  hΔ.1

/-- Every square subdeterminant of `A_C` has absolute value at most `Δ` when
`IsLargestAbsSubdeterminantBound A_C Δ` holds. -/
theorem abs_subdet_le
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {Δ : ℝ}
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ)
    {k : ℕ}
    (rows : Fin k ↪ Fin m)
    (cols : Fin k ↪ Fin nC) :
    |(A_C.submatrix rows cols).det| ≤ Δ :=
  hΔ.2.1 rows cols

/-- A largest absolute subdeterminant bound is attained either by `1` itself or by the absolute
value of a square subdeterminant of `A_C`. -/
theorem eq_one_or_exists_abs_subdet_eq
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {Δ : ℝ}
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ) :
    Δ = 1 ∨
      ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
        Δ = |(A_C.submatrix rows cols).det| :=
  hΔ.2.2

/-- If `Δ ≠ 1`, then `IsLargestAbsSubdeterminantBound A_C Δ` is attained by the absolute
value of a square subdeterminant of `A_C`. -/
theorem exists_abs_subdet_eq_of_ne_one
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {Δ : ℝ}
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ)
    (hΔ_ne : Δ ≠ 1) :
    ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
      Δ = |(A_C.submatrix rows cols).det| := by
  rcases hΔ.eq_one_or_exists_abs_subdet_eq with hΔ_eq | hΔ_subdet
  · exact False.elim (hΔ_ne hΔ_eq)
  · exact hΔ_subdet


/-- An entrywise integral real matrix and its largest absolute square subdeterminant
bound lift to an integer matrix and an integer upper bound with the same values. -/
theorem exists_intCast
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (hA_C_int : ∀ i : Fin m, ∀ j : Fin nC, ∃ z : ℤ, A_C i j = (z : ℝ))
    {Δ : ℝ}
    (hDelta : IsLargestAbsSubdeterminantBound A_C Δ) :
    ∃ A_Z : Matrix (Fin m) (Fin nC) ℤ, ∃ D : ℤ,
      (∀ i j, A_C i j = (A_Z i j : ℝ)) ∧
        (D : ℝ) = Δ ∧
        1 ≤ D ∧
        ∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
          |(A_Z.submatrix rows cols).det| ≤ D := by
  classical
  let A_Z : Matrix (Fin m) (Fin nC) ℤ :=
    fun i j ↦ Classical.choose (hA_C_int i j)
  have hA_Z : ∀ i j, A_C i j = (A_Z i j : ℝ) := by
    intro i j
    exact Classical.choose_spec (hA_C_int i j)
  have hdet_cast :
      ∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
      ((A_Z.submatrix rows cols).det : ℝ) = (A_C.submatrix rows cols).det := by
    intro k rows cols
    have hmatrix :
        (A_Z.submatrix rows cols).map (Int.castRingHom ℝ) =
          A_C.submatrix rows cols := by
      ext i j
      simp [Matrix.submatrix_apply, hA_Z]
    calc
      ((A_Z.submatrix rows cols).det : ℝ) =
          ((A_Z.submatrix rows cols).map (Int.castRingHom ℝ)).det := by
            simpa using
              RingHom.map_det (Int.castRingHom ℝ) (A_Z.submatrix rows cols)
      _ = (A_C.submatrix rows cols).det := congrArg Matrix.det hmatrix
  rcases hDelta.eq_one_or_exists_abs_subdet_eq with hDelta_one | hDelta_attained
  · refine ⟨A_Z, 1, hA_Z, ?_, le_rfl, ?_⟩
    · norm_num [hDelta_one]
    · intro k rows cols
      have hbound := hDelta.abs_subdet_le rows cols
      rw [hDelta_one] at hbound
      rw [← hdet_cast rows cols] at hbound
      exact_mod_cast hbound
  · rcases hDelta_attained with ⟨k, rows, cols, hDelta_eq⟩
    let D : ℤ := |(A_Z.submatrix rows cols).det|
    have hD_cast : (D : ℝ) = Δ := by
      calc
        (D : ℝ) = |((A_Z.submatrix rows cols).det : ℝ)| := by simp [D]
        _ = |(A_C.submatrix rows cols).det| := by rw [hdet_cast rows cols]
        _ = Δ := hDelta_eq.symm
    have hD_one : 1 ≤ D := by
      have hreal : (1 : ℝ) ≤ (D : ℝ) := by
        rw [hD_cast]
        exact hDelta.one_le
      exact_mod_cast hreal
    refine ⟨A_Z, D, hA_Z, hD_cast, hD_one, ?_⟩
    intro s selectedRows selectedCols
    have hbound := hDelta.abs_subdet_le selectedRows selectedCols
    rw [← hD_cast, ← hdet_cast selectedRows selectedCols] at hbound
    exact_mod_cast hbound

end IsLargestAbsSubdeterminantBound

end
