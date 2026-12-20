/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Rectangular matrix rank normal form

A finite type indexes pivots in distinct rows and columns. Each pivot is `1`
and every other entry is `0`. Two-sided invertible multiplication gives the
associated notion of attainability.
-/

@[expose] public section

universe u v

namespace MatDecompFormal.Instances

open Matrix

variable {R : Type v} {m n : Type u}

/-- Lightweight matrix invertibility witness with an explicit two-sided inverse. -/
def GaussInvertibleMatrix [Semiring R] [Fintype m] [DecidableEq m]
    (P : Matrix m m R) : Prop :=
  ∃ inv : Matrix m m R, inv * P = 1 ∧ P * inv = 1

/-- A square matrix has a two-sided inverse exactly when it is a unit. -/
theorem gaussInvertibleMatrix_iff_isUnit [Semiring R] [Fintype m] [DecidableEq m]
    {P : Matrix m m R} : GaussInvertibleMatrix P ↔ IsUnit P := by
  rw [isUnit_iff_exists]
  simp only [GaussInvertibleMatrix, and_comm]

/-- The identity matrix has a two-sided inverse. -/
lemma gaussInvertibleMatrix_one [Semiring R] [Fintype m] [DecidableEq m] :
    GaussInvertibleMatrix (1 : Matrix m m R) :=
  gaussInvertibleMatrix_iff_isUnit.mpr isUnit_one

/-- The product of two matrices with two-sided inverses has a two-sided inverse. -/
lemma GaussInvertibleMatrix.mul [Semiring R] [Fintype m] [DecidableEq m]
    {P Q : Matrix m m R}
    (hP : GaussInvertibleMatrix P) (hQ : GaussInvertibleMatrix Q) :
    GaussInvertibleMatrix (P * Q) :=
  gaussInvertibleMatrix_iff_isUnit.mpr
    ((gaussInvertibleMatrix_iff_isUnit.mp hP).mul (gaussInvertibleMatrix_iff_isUnit.mp hQ))

/-- Finite pivot data for a rectangular rank normal form, with distinct pivot rows
and columns, entries `1` at the paired positions, and entries `0` elsewhere. -/
structure GaussRankBlockData
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G : Matrix m n R) where
  r : Type u
  fintype_r : Fintype r
  row : r → m
  col : r → n
  row_injective : Function.Injective row
  col_injective : Function.Injective col
  entry_one : ∀ k, G (row k) (col k) = 1
  entry_zero : ∀ i j, (∀ k, row k ≠ i ∨ col k ≠ j) → G i j = 0

/-- Predicate saying a matrix is in data-oriented Gauss/rank normal form. -/
def IsGaussRankNormalForm
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G : Matrix m n R) : Prop :=
  Nonempty (GaussRankBlockData G)

/-- Two-sided equivalence to a rank-normal-form matrix. -/
def HasGaussRankNormalForm
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) : Prop :=
  ∃ P : Matrix m m R, ∃ Q : Matrix n n R, ∃ G : Matrix m n R,
    GaussInvertibleMatrix P ∧
    GaussInvertibleMatrix Q ∧
    IsGaussRankNormalForm G ∧
    G = P * A * Q

/-- A rectangular matrix over a semiring factors as `P * T * Q` with two-sided
invertible square factors `P` and `Q` and a rank-normal middle factor `T`. -/
def HasTriangularEquivalence
    {R : Type v} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) : Prop :=
  ∃ P : Matrix m m R, ∃ Q : Matrix n n R, ∃ T : Matrix m n R,
    GaussInvertibleMatrix (R := R) (m := m) P ∧
    GaussInvertibleMatrix (R := R) (m := n) Q ∧
    IsGaussRankNormalForm T ∧
    A = P * T * Q

/-- A two-sided inverse of a square matrix is itself two-sided invertible. -/
lemma gaussInvertibleMatrix_inverse
    {R : Type v} [Semiring R] [Fintype m] [DecidableEq m]
    {P Pinv : Matrix m m R}
    (hleft : Pinv * P = 1) (hright : P * Pinv = 1) :
    GaussInvertibleMatrix Pinv :=
  ⟨P, hright, hleft⟩

/-- If two-sided invertible multiplication sends `A` to a rank-normal matrix `G`,
then `A` factors as `P * G * Q` with two-sided invertible `P` and `Q`. -/
theorem hasTriangularEquivalence_of_gauss
    {R : Type v} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R}
    (hA : HasGaussRankNormalForm (R := R) (m := m) (n := n) A) :
    HasTriangularEquivalence A := by
  rcases hA with ⟨P, Q, G, hP, hQ, hG, hEq⟩
  rcases hP with ⟨Pinv, hP_left, hP_right⟩
  rcases hQ with ⟨Qinv, hQ_left, hQ_right⟩
  refine ⟨Pinv, Qinv, G,
    gaussInvertibleMatrix_inverse hP_left hP_right,
    gaussInvertibleMatrix_inverse hQ_left hQ_right,
    hG, ?_⟩
  calc
    A = (Pinv * P) * A * (Q * Qinv) := by
      simp [hP_left, hQ_right]
    _ = Pinv * (P * A * Q) * Qinv := by
      simp [Matrix.mul_assoc]
    _ = Pinv * G * Qinv := by
      rw [← hEq]

/-- If `A` factors as `P * T * Q` with a rank-normal middle matrix and two-sided
invertible outer factors, then two-sided invertible multiplication sends `A` to `T`. -/
theorem gauss_of_hasTriangularEquivalence
    {R : Type v} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R}
    (hA : HasTriangularEquivalence A) :
    HasGaussRankNormalForm (R := R) (m := m) (n := n) A := by
  rcases hA with ⟨P, Q, T, hP, hQ, hT, hEq⟩
  rcases hP with ⟨Pinv, hP_left, hP_right⟩
  rcases hQ with ⟨Qinv, hQ_left, hQ_right⟩
  refine ⟨Pinv, Qinv, T,
    gaussInvertibleMatrix_inverse hP_left hP_right,
    gaussInvertibleMatrix_inverse hQ_left hQ_right,
    hT, ?_⟩
  calc
    T = (Pinv * P) * T * (Q * Qinv) := by
      simp [hP_left, hQ_right]
    _ = Pinv * (P * T * Q) * Qinv := by
      simp [Matrix.mul_assoc]
    _ = Pinv * A * Qinv := by
      rw [← hEq]

/-- Empty rank-normal-form data for a zero matrix. -/
noncomputable def gaussRankBlockData_zero
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G : Matrix m n R) (hG : G = 0) :
    GaussRankBlockData G where
  r := ULift Empty
  fintype_r := inferInstance
  row := fun k => Empty.elim k.down
  col := fun k => Empty.elim k.down
  row_injective := by intro k; cases k.down
  col_injective := by intro k; cases k.down
  entry_one := by intro k; cases k.down
  entry_zero := by
    intro i j _h
    simp [hG]

/-- The zero matrix is in rank normal form with no pivots. -/
lemma isGaussRankNormalForm_zero
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    IsGaussRankNormalForm (0 : Matrix m n R) :=
  ⟨gaussRankBlockData_zero 0 rfl⟩

/-- Zero matrices have a trivial rank normal form. -/
theorem hasGaussRankNormalForm_zero
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    HasGaussRankNormalForm (0 : Matrix m n R) := by
  refine ⟨1, 1, 0, gaussInvertibleMatrix_one, gaussInvertibleMatrix_one,
    isGaussRankNormalForm_zero, ?_⟩
  simp

/-- A matrix with an empty row type is zero. -/
lemma gauss_matrix_eq_zero_of_isEmpty_rows
    [Semiring R] [Fintype m] [Fintype n] [IsEmpty m] (A : Matrix m n R) :
    A = 0 :=
  Subsingleton.elim _ _

/-- A matrix with an empty column type is zero. -/
lemma gauss_matrix_eq_zero_of_isEmpty_cols
    [Semiring R] [Fintype m] [Fintype n] [IsEmpty n] (A : Matrix m n R) :
    A = 0 :=
  Subsingleton.elim _ _

/-- Base witness for matrices with empty row type. -/
theorem base_gauss_empty_rows
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [IsEmpty m] (A : Matrix m n R) :
    HasGaussRankNormalForm A := by
  rw [gauss_matrix_eq_zero_of_isEmpty_rows A]
  exact hasGaussRankNormalForm_zero

/-- Base witness for matrices with empty column type. -/
theorem base_gauss_empty_cols
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [IsEmpty n] (A : Matrix m n R) :
    HasGaussRankNormalForm A := by
  rw [gauss_matrix_eq_zero_of_isEmpty_cols A]
  exact hasGaussRankNormalForm_zero

/-- Reindexing preserves explicit matrix invertibility. -/
lemma gaussInvertibleMatrix_reindex
    [Semiring R] {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α R} (hA : GaussInvertibleMatrix A) :
    GaussInvertibleMatrix (Matrix.reindex e e A) :=
  gaussInvertibleMatrix_iff_isUnit.mpr
    ((gaussInvertibleMatrix_iff_isUnit.mp hA).map (Matrix.reindexRingEquiv R e))

/-- Relabel the rows and columns of a pivot payload independently, retaining its
pivot index type and finite enumeration. -/
def GaussRankBlockData.reindex
    [Semiring R] {m' n' : Type u}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {G : Matrix m n R}
    (data : GaussRankBlockData G) :
    GaussRankBlockData (Matrix.reindex em en G) where
  r := data.r
  fintype_r := data.fintype_r
  row := fun k => em (data.row k)
  col := fun k => en (data.col k)
  row_injective := by
    intro a b h
    exact data.row_injective (em.injective h)
  col_injective := by
    intro a b h
    exact data.col_injective (en.injective h)
  entry_one := by
    intro k
    simp [data.entry_one k]
  entry_zero := by
    intro i j h
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    apply data.entry_zero
    intro k
    specialize h k
    rcases h with hrow | hcol
    · exact Or.inl (fun hk => hrow (by simp [hk]))
    · exact Or.inr (fun hk => hcol (by simp [hk]))

/-- Independent row and column reindexing preserves rank normal form. -/
theorem isGaussRankNormalForm_reindex
    [Semiring R] {m' n' : Type u}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {G : Matrix m n R}
    (hG : IsGaussRankNormalForm G) :
    IsGaussRankNormalForm (Matrix.reindex em en G) := by
  rcases hG with ⟨data⟩
  exact ⟨data.reindex em en⟩

/-- Reindexing preserves rank normal-form equivalence. -/
theorem hasGaussRankNormalForm_reindex
    [Semiring R] {m' n' : Type u}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {A : Matrix m n R}
    (hA : HasGaussRankNormalForm A) :
    HasGaussRankNormalForm (Matrix.reindex em en A) := by
  rcases hA with ⟨P, Q, G, hP, hQ, hG, hEq⟩
  refine ⟨Matrix.reindex em em P, Matrix.reindex en en Q,
    Matrix.reindex em en G, gaussInvertibleMatrix_reindex em hP,
    gaussInvertibleMatrix_reindex en hQ,
    isGaussRankNormalForm_reindex em en hG, ?_⟩
  have hEq' := congrArg (Matrix.reindex em en) hEq
  simpa [Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hEq'

/--
Transport a Gauss rank normal-form witness across a two-sided invertible
transformation.
-/
theorem gauss_transport_twoSidedUnits
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P₀ : Matrix m m R) (Q₀ : Matrix n n R)
    (A B : Matrix m n R)
    (hP₀ : GaussInvertibleMatrix P₀) (hQ₀ : GaussInvertibleMatrix Q₀)
    (hB : B = P₀ * A * Q₀)
    (hNF : HasGaussRankNormalForm B) :
    HasGaussRankNormalForm A := by
  rcases hNF with ⟨PB, QB, G, hPB, hQB, hG, hEqB⟩
  refine ⟨PB * P₀, Q₀ * QB, G, hPB.mul hP₀, hQ₀.mul hQB, hG, ?_⟩
  calc
    G = PB * B * QB := hEqB
    _ = PB * (P₀ * A * Q₀) * QB := by rw [hB]
    _ = (PB * P₀) * A * (Q₀ * QB) := by simp [Matrix.mul_assoc]

section BlockLift

variable [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Prepend one pivot to rank-normal-form data. -/
noncomputable def gaussRankBlockData_blockDiag_unit
    {G : Matrix m n R} (data : GaussRankBlockData G) :
    GaussRankBlockData
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 G :
        Matrix (Unit ⊕ m) (Unit ⊕ n) R) where
  r := Unit ⊕ data.r
  fintype_r := @instFintypeSum Unit data.r inferInstance data.fintype_r
  row := Sum.elim (fun _ => Sum.inl ()) (fun k => Sum.inr (data.row k))
  col := Sum.elim (fun _ => Sum.inl ()) (fun k => Sum.inr (data.col k))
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
  entry_one := by
    intro k
    cases k with
    | inl u => simp
    | inr k => simpa using data.entry_one k
  entry_zero := by
    intro i j h
    cases i with
    | inl iu =>
        cases j with
        | inl ju =>
            exfalso
            exact (h (Sum.inl ())).elim (by simp) (by simp)
        | inr jn => simp
    | inr im =>
        cases j with
        | inl ju => simp
        | inr jn =>
            apply data.entry_zero
            intro k
            specialize h (Sum.inr k)
            rcases h with hrow | hcol
            · exact Or.inl (fun hk => hrow (by simp [hk]))
            · exact Or.inr (fun hk => hcol (by simp [hk]))

/-- Adjoining a leading unit pivot preserves rank normal form. -/
lemma isGaussRankNormalForm_blockDiag_unit
    {G : Matrix m n R} (hG : IsGaussRankNormalForm G) :
    IsGaussRankNormalForm
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 G :
        Matrix (Unit ⊕ m) (Unit ⊕ n) R) := by
  rcases hG with ⟨data⟩
  exact ⟨gaussRankBlockData_blockDiag_unit data⟩

/-- Adjoining a leading identity block preserves two-sided invertibility. -/
lemma gaussInvertibleMatrix_blockDiag_one
    {α : Type u} [Fintype α] [DecidableEq α] {P : Matrix α α R}
    (hP : GaussInvertibleMatrix P) :
    GaussInvertibleMatrix
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 P :
        Matrix (Unit ⊕ α) (Unit ⊕ α) R) := by
  rcases hP with ⟨Pinv, hleft, hright⟩
  refine ⟨fromBlocks (1 : Matrix Unit Unit R) 0 0 Pinv, ?_, ?_⟩
  · calc
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 Pinv :
          Matrix (Unit ⊕ α) (Unit ⊕ α) R) *
          fromBlocks (1 : Matrix Unit Unit R) 0 0 P =
          fromBlocks (1 : Matrix Unit Unit R) 0 0 (Pinv * P) := by
        simp [fromBlocks_multiply]
      _ = 1 := by
        rw [hleft]
        exact Matrix.fromBlocks_one
  · calc
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 P :
          Matrix (Unit ⊕ α) (Unit ⊕ α) R) *
          fromBlocks (1 : Matrix Unit Unit R) 0 0 Pinv =
          fromBlocks (1 : Matrix Unit Unit R) 0 0 (P * Pinv) := by
        simp [fromBlocks_multiply]
      _ = 1 := by
        rw [hright]
        exact Matrix.fromBlocks_one

/-- Adjoining a trailing identity block preserves two-sided invertibility. -/
lemma gaussInvertibleMatrix_blockDiag_right_one
    {κ : Type u} [Fintype κ] [DecidableEq κ]
    {Q : Matrix n n R} (hQ : GaussInvertibleMatrix Q) :
    GaussInvertibleMatrix
      (fromBlocks Q 0 0 (1 : Matrix κ κ R) :
        Matrix (n ⊕ κ) (n ⊕ κ) R) := by
  rcases hQ with ⟨Qinv, hleft, hright⟩
  refine ⟨fromBlocks Qinv 0 0 (1 : Matrix κ κ R), ?_, ?_⟩
  · calc
      (fromBlocks Qinv 0 0 (1 : Matrix κ κ R) :
          Matrix (n ⊕ κ) (n ⊕ κ) R) *
          fromBlocks Q 0 0 (1 : Matrix κ κ R) =
          fromBlocks (Qinv * Q) 0 0 (1 : Matrix κ κ R) := by
        simp [fromBlocks_multiply]
      _ = 1 := by
        rw [hleft]
        exact Matrix.fromBlocks_one
  · calc
      (fromBlocks Q 0 0 (1 : Matrix κ κ R) :
          Matrix (n ⊕ κ) (n ⊕ κ) R) *
          fromBlocks Qinv 0 0 (1 : Matrix κ κ R) =
          fromBlocks (Q * Qinv) 0 0 (1 : Matrix κ κ R) := by
        simp [fromBlocks_multiply]
      _ = 1 := by
        rw [hright]
        exact Matrix.fromBlocks_one

/-- Lift a tail rank normal form through a block diagonal head pivot. -/
theorem gauss_blockDiag_unit
    {A : Matrix m n R} (hA : HasGaussRankNormalForm A) :
    HasGaussRankNormalForm
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 A :
        Matrix (Unit ⊕ m) (Unit ⊕ n) R) := by
  rcases hA with ⟨P, Q, G, hP, hQ, hG, hEq⟩
  let Pblk : Matrix (Unit ⊕ m) (Unit ⊕ m) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 P
  let Qblk : Matrix (Unit ⊕ n) (Unit ⊕ n) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 Q
  let Gblk : Matrix (Unit ⊕ m) (Unit ⊕ n) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 G
  refine ⟨Pblk, Qblk, Gblk, ?_, ?_, ?_, ?_⟩
  · exact gaussInvertibleMatrix_blockDiag_one hP
  · exact gaussInvertibleMatrix_blockDiag_one hQ
  · exact isGaussRankNormalForm_blockDiag_unit hG
  · calc
      Gblk = fromBlocks (1 : Matrix Unit Unit R) 0 0 (P * A * Q) := by
        simp [Gblk, hEq]
      _ = Pblk *
            (fromBlocks (1 : Matrix Unit Unit R) 0 0 A :
              Matrix (Unit ⊕ m) (Unit ⊕ n) R) * Qblk := by
        simp [Pblk, Qblk, fromBlocks_multiply, Matrix.mul_assoc]

/-- Lift from an isolated-pivot block-ready matrix. -/
theorem gauss_of_blockReady_reindex
    (A : Matrix (Unit ⊕ m) (Unit ⊕ n) R)
    (h₁₁ : A.toBlocks₁₁ = 1)
    (h₁₂ : A.toBlocks₁₂ = 0) (h₂₁ : A.toBlocks₂₁ = 0)
    (hTail : HasGaussRankNormalForm A.toBlocks₂₂) :
    HasGaussRankNormalForm A := by
  have hA :
      A =
        fromBlocks (1 : Matrix Unit Unit R) 0 0 A.toBlocks₂₂ := by
    exact (Matrix.ext_iff_blocks).2 ⟨h₁₁, h₁₂, h₂₁, rfl⟩
  rw [hA]
  exact gauss_blockDiag_unit hTail

end BlockLift

end MatDecompFormal.Instances
