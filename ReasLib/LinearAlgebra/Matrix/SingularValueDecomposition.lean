/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import ReasLib.LinearAlgebra.Matrix.Unitary

/-!
# Rectangular singular value decomposition

Finite placement data describes nonnegative diagonal factors on independently
indexed rows and columns. The resulting factorization is preserved by unitary
transformations, block extension, and reindexing.
-/

@[expose] public section

namespace MatDecompFormal.Instances

open Matrix

variable {m n : Type*}

/--
Finite placement data for a rectangular nonnegative diagonal matrix.

The maps `row` and `col` identify where each listed singular value is placed.
The `entry_eq` field states that `S` is zero away from the listed pairs and has
the listed nonnegative real values on them. The injectivity assumptions prevent
two listed values from competing for the same row or column.
-/
structure RectangularDiagonalData
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℂ) where
  r : Type
  fintype_r : Fintype r
  row : r → m
  col : r → n
  sigma : r → ℝ
  sigma_nonneg : ∀ k, 0 ≤ sigma k
  row_injective : Function.Injective row
  col_injective : Function.Injective col
  entry_eq :
    ∀ i j,
      S i j =
        ∑ k ∈ fintype_r.elems, if row k = i ∧ col k = j then (sigma k : ℂ) else 0

section PlacementEntries

universe u

variable {m n : Type u}

/--
At the row and column listed for `k` in a rectangular diagonal placement,
the entry of `S` is the listed value `data.sigma k` cast to ℂ.
-/
lemma RectangularDiagonalData.entry_row_col
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {S : Matrix m n ℂ} (data : RectangularDiagonalData S) (k : data.r) :
    S (data.row k) (data.col k) = (data.sigma k : ℂ) := by
  rw [data.entry_eq]
  rw [Finset.sum_eq_single_of_mem k (data.fintype_r.complete k)]
  · simp
  · intro k' _ hk'
    by_cases hrow : data.row k' = data.row k
    · have hcol : data.col k' ≠ data.col k := by
        intro hc
        exact hk' (data.col_injective hc)
      simp [hrow, hcol]
    · simp [hrow]

/--
In the column listed for `k` in a rectangular diagonal placement, every
entry away from the row listed for `k` is zero.
-/
lemma RectangularDiagonalData.entry_col_eq_zero_of_row_ne
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {S : Matrix m n ℂ} (data : RectangularDiagonalData S)
    {i : m} (k : data.r) (hi : i ≠ data.row k) :
    S i (data.col k) = 0 := by
  rw [data.entry_eq]
  refine Finset.sum_eq_zero ?_
  intro k' _
  by_cases hrow : data.row k' = i
  · have hcol : data.col k' ≠ data.col k := by
      intro hc
      have hk : k' = k := data.col_injective hc
      subst hk
      exact hi hrow.symm
    simp [hrow, hcol]
  · simp [hrow]

/--
At the column listed for `k` in a rectangular diagonal placement, the diagonal
entry of the right Gram matrix `Sᴴ * S` is the square of the listed value
`data.sigma k`.
-/
lemma RectangularDiagonalData.rightGram_entry_col
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {S : Matrix m n ℂ} (data : RectangularDiagonalData S) (k : data.r) :
    (Sᴴ * S) (data.col k) (data.col k) =
      (data.sigma k : ℂ) * (data.sigma k : ℂ) := by
  rw [Matrix.mul_apply]
  rw [Fintype.sum_eq_single (data.row k)]
  · simp [Matrix.conjTranspose_apply, data.entry_row_col k]
  · intro i hi
    have hzero : S i (data.col k) = 0 :=
      data.entry_col_eq_zero_of_row_ne k hi
    simp [Matrix.conjTranspose_apply, hzero]

end PlacementEntries

/-- A matrix admits a finite placement of nonnegative real entries in distinct rows
and columns, with all other entries zero. -/
def IsRectangularDiagonalNonnegative
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℂ) : Prop :=
  Nonempty (RectangularDiagonalData S)

/-- A rectangular complex matrix factors as `U * S * Vᴴ` with square unitary factors
and a rectangular nonnegative diagonal middle factor. -/
def HasSVD
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : Prop :=
  ∃ U : Matrix m m ℂ, ∃ V : Matrix n n ℂ, ∃ S : Matrix m n ℂ,
    IsUnitaryMatrix U ∧
    IsUnitaryMatrix V ∧
    IsRectangularDiagonalNonnegative S ∧
    A = U * S * Vᴴ

/-- Empty rectangular diagonal data for the zero matrix. -/
noncomputable def rectangularDiagonalData_zero
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℂ) (hS : S = 0) :
    RectangularDiagonalData S where
  r := Empty
  fintype_r := inferInstance
  row := Empty.elim
  col := Empty.elim
  sigma := Empty.elim
  sigma_nonneg := by intro k; cases k
  row_injective := by intro k; cases k
  col_injective := by intro k; cases k
  entry_eq := by
    intro i j
    simp [hS, Finset.eq_empty_of_isEmpty]

/-- The zero matrix admits a rectangular diagonal placement with no listed entries. -/
lemma isRectangularDiagonalNonnegative_zero
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    IsRectangularDiagonalNonnegative (0 : Matrix m n ℂ) :=
  ⟨rectangularDiagonalData_zero 0 rfl⟩

/-- The zero matrix has an SVD with identity unitary factors and zero middle factor. -/
theorem hasSVD_zero
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    HasSVD (0 : Matrix m n ℂ) := by
  refine ⟨1, 1, 0, isUnitaryMatrix_one, isUnitaryMatrix_one, ?_, ?_⟩
  · exact isRectangularDiagonalNonnegative_zero
  · simp

/-- A matrix with an empty row type has an SVD. -/
theorem base_svd_empty_rows
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [IsEmpty m]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  rw [Subsingleton.elim A 0]
  exact hasSVD_zero

/-- A matrix with an empty column type has an SVD. -/
theorem base_svd_empty_cols
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [IsEmpty n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  rw [Subsingleton.elim A 0]
  exact hasSVD_zero

/--
Transport an SVD witness across a two-sided unitary transformation.

If `U` and `V` are unitary, `B = Uᴴ * A * V`, and `B` has an SVD, then `A`
has an SVD by multiplying the left and right singular-vector factors by
`U` and `V`, respectively.
-/
theorem svd_transport_twoSidedUnitary
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix m m ℂ) (V : Matrix n n ℂ)
    (A B : Matrix m n ℂ)
    (hU : IsUnitaryMatrix U) (hV : IsUnitaryMatrix V)
    (hB : B = Uᴴ * A * V)
    (hSVD : HasSVD B) :
    HasSVD A := by
  rcases hSVD with ⟨UB, VB, S, hUB, hVB, hS, hEqB⟩
  refine ⟨U * UB, V * VB, S, isUnitaryMatrix_mul hU hUB,
    isUnitaryMatrix_mul hV hVB, hS, ?_⟩
  calc
    A = (U * Uᴴ) * A * (V * Vᴴ) := by
      simp [hU.2, hV.2]
    _ = U * (Uᴴ * A * V) * Vᴴ := by
      simp [Matrix.mul_assoc]
    _ = U * B * Vᴴ := by
      rw [← hB]
    _ = U * (UB * S * VBᴴ) * Vᴴ := by
      rw [hEqB]
    _ = (U * UB) * S * (V * VB)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]

section BlockLift

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Prepend one nonnegative head entry to rectangular diagonal data. -/
noncomputable def rectangularDiagonalData_blockDiag_unit
    (σ : ℝ) (hσ : 0 ≤ σ) {S : Matrix m n ℂ}
    (data : RectangularDiagonalData S) :
    RectangularDiagonalData
      (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 S :
        Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) where
  r := Unit ⊕ data.r
  fintype_r := @instFintypeSum Unit data.r inferInstance data.fintype_r
  row := Sum.elim (fun _ => Sum.inl ()) (fun k => Sum.inr (data.row k))
  col := Sum.elim (fun _ => Sum.inl ()) (fun k => Sum.inr (data.col k))
  sigma := Sum.elim (fun _ => σ) data.sigma
  sigma_nonneg := by
    intro k
    cases k with
    | inl u => exact hσ
    | inr k => exact data.sigma_nonneg k
  row_injective := by
    intro a b h
    cases a with
    | inl au =>
        cases b with
        | inl bu => simp
        | inr bk => cases h
    | inr ak =>
        cases b with
        | inl bu => cases h
        | inr bk =>
            simp only [Sum.elim_inr, Sum.inr.injEq] at h
            exact congrArg Sum.inr (data.row_injective h)
  col_injective := by
    intro a b h
    cases a with
    | inl au =>
        cases b with
        | inl bu => simp
        | inr bk => cases h
    | inr ak =>
        cases b with
        | inl bu => cases h
        | inr bk =>
            simp only [Sum.elim_inr, Sum.inr.injEq] at h
            exact congrArg Sum.inr (data.col_injective h)
  entry_eq := by
    intro i j
    change _ = ∑ k ∈ (Finset.univ : Finset Unit).disjSum data.fintype_r.elems, _
    rw [Finset.sum_disjSum]
    cases i with
    | inl iu =>
        cases j with
        | inl ju =>
            simp
        | inr jn =>
            simp
    | inr im =>
        cases j with
        | inl ju =>
            simp
        | inr jn =>
            simpa using data.entry_eq im jn

/-- Adjoining a nonnegative scalar block preserves rectangular nonnegative diagonality. -/
lemma isRectangularDiagonalNonnegative_blockDiag_unit
    (σ : ℝ) (hσ : 0 ≤ σ) {S : Matrix m n ℂ}
    (hS : IsRectangularDiagonalNonnegative S) :
    IsRectangularDiagonalNonnegative
      (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 S :
        Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) := by
  rcases hS with ⟨data⟩
  exact ⟨rectangularDiagonalData_blockDiag_unit σ hσ data⟩

/-- Adjoining a nonnegative scalar block to a matrix with an SVD preserves existence of an SVD. -/
theorem svd_blockDiag_unit
    (σ : ℝ) (hσ : 0 ≤ σ) {A : Matrix m n ℂ} (hA : HasSVD A) :
    HasSVD
      (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 A :
        Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) := by
  rcases hA with ⟨U, V, S, hU, hV, hS, hEq⟩
  let Ublk : Matrix (Unit ⊕ m) (Unit ⊕ m) ℂ :=
    fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 U
  let Vblk : Matrix (Unit ⊕ n) (Unit ⊕ n) ℂ :=
    fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 V
  let Sblk : Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ :=
    fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 S
  refine ⟨Ublk, Vblk, Sblk, ?_, ?_, ?_, ?_⟩
  · exact isUnitaryMatrix_blockDiag_one hU
  · exact isUnitaryMatrix_blockDiag_one hV
  · exact isRectangularDiagonalNonnegative_blockDiag_unit σ hσ hS
  · calc
      (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 A :
          Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ)
          = fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 (U * S * Vᴴ) := by
        rw [hEq]
      _ = Ublk * Sblk * Vblkᴴ := by
        simp [Ublk, Vblk, Sblk, Matrix.fromBlocks_conjTranspose, fromBlocks_multiply,
          Matrix.mul_assoc]

end BlockLift

section Reindex

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Independently relabel the rows and columns of a rectangular diagonal placement,
retaining its finite enumeration and nonnegative profile. -/
def RectangularDiagonalData.reindex
    {m' n' : Type*} [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {S : Matrix m n ℂ}
    (data : RectangularDiagonalData S) :
    RectangularDiagonalData (Matrix.reindex em en S) where
  r := data.r
  fintype_r := data.fintype_r
  row := fun k => em (data.row k)
  col := fun k => en (data.col k)
  sigma := data.sigma
  sigma_nonneg := data.sigma_nonneg
  row_injective := fun _ _ h => data.row_injective (em.injective h)
  col_injective := fun _ _ h => data.col_injective (en.injective h)
  entry_eq := by
    intro i j
    have hentry := data.entry_eq (em.symm i) (en.symm j)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hentry]
    apply Finset.sum_congr rfl
    intro k _hk
    have hrow : (em (data.row k) = i) ↔ (data.row k = em.symm i) := by
      constructor
      · intro h
        exact em.injective (by simpa using h)
      · intro h
        simp [h]
    have hcol : (en (data.col k) = j) ↔ (data.col k = en.symm j) := by
      constructor
      · intro h
        exact en.injective (by simpa using h)
      · intro h
        simp [h]
    by_cases h :
        data.row k = em.symm i ∧ data.col k = en.symm j
    · simp [h]
    · have h' : ¬ (em (data.row k) = i ∧ en (data.col k) = j) := by
        intro hp
        exact h ⟨hrow.1 hp.1, hcol.1 hp.2⟩
      simp [h, h']

/-- Independent row and column reindexing preserves existence of an SVD. -/
theorem svd_reindex
    {m' n' : Type*} [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {A : Matrix m n ℂ} (hA : HasSVD A) :
    HasSVD (Matrix.reindex em en A) := by
  rcases hA with ⟨U, V, S, hU, hV, hS, hEq⟩
  refine ⟨Matrix.reindex em em U, Matrix.reindex en en V, Matrix.reindex em en S,
    isUnitaryMatrix_reindex em hU, isUnitaryMatrix_reindex en hV, ?_, ?_⟩
  · rcases hS with ⟨data⟩
    exact ⟨data.reindex em en⟩
  · have hEq' := congrArg (Matrix.reindex em en) hEq
    simpa [Matrix.conjTranspose_reindex, Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hEq'

end Reindex

end MatDecompFormal.Instances
