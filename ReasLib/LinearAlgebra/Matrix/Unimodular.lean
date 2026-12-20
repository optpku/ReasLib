/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Unimodular integer matrices

A rectangular integer matrix is unimodular if it has full row rank
and every square minor formed using all rows has determinant in
`{0, 1, -1}`. Full row rank forces the number of columns to be at
least the number of rows. In the square case, unimodularity is
equivalent to the determinant being an integer unit.
-/

@[expose] public section

namespace Matrix

variable {m n : ℕ}

/-- An integer matrix is unimodular when it has full row rank and every maximal
column minor has determinant equal to a sign. -/
structure IsUnimodular (A : Matrix (Fin m) (Fin n) ℤ) : Prop where
  /-- The matrix has full row rank. -/
  rank_eq : A.rank = m
  /-- Every maximal column minor has determinant in the range of `SignType.cast`. -/
  det_submatrix_mem :
    ∀ cols : Fin m ↪ Fin n,
      (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ)

/-- Construct unimodularity from full row rank and the maximal-minor condition. -/
def IsUnimodular.ofConditions {A : Matrix (Fin m) (Fin n) ℤ} (hRank : A.rank = m)
    (hDet :
      ∀ cols : Fin m ↪ Fin n,
        (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ)) :
    A.IsUnimodular where
  rank_eq := hRank
  det_submatrix_mem := hDet

/-- Unimodularity is equivalent to its rank and maximal-minor conditions. -/
theorem isUnimodular_iff (A : Matrix (Fin m) (Fin n) ℤ) :
    A.IsUnimodular ↔
      A.rank = m ∧
        ∀ cols : Fin m ↪ Fin n,
          (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  constructor
  · intro hA
    exact ⟨hA.rank_eq, hA.det_submatrix_mem⟩
  · rintro ⟨hRank, hDet⟩
    exact IsUnimodular.ofConditions hRank hDet

/-- A unimodular integer matrix has at least as many columns as rows. -/
theorem IsUnimodular.width_le {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsUnimodular) : m ≤ n := by
  calc
    m = A.rank := hA.rank_eq.symm
    _ ≤ n := Matrix.rank_le_width A

/-- Every maximal column minor of a unimodular integer matrix has determinant in
the range of `SignType.cast`. -/
theorem IsUnimodular.det_mem {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsUnimodular) (cols : Fin m ↪ Fin n) :
    (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  exact hA.det_submatrix_mem cols

/-- For a square integer matrix, unimodularity is equivalent to having a unit determinant. -/
theorem isUnimodular_iff_isUnit_det (A : Matrix (Fin n) (Fin n) ℤ) :
    A.IsUnimodular ↔ IsUnit A.det := by
  classical
  constructor
  · intro hA
    have hCols : LinearIndependent ℤ A.col := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      calc
        Fintype.card (Fin n) = n := Fintype.card_fin n
        _ = A.rank := hA.rank_eq.symm
        _ = Module.finrank ℤ (Submodule.span ℤ (Set.range A.col)) :=
          A.rank_eq_finrank_span_cols
    have hDetNe : A.det ≠ 0 := by
      intro hDetZero
      obtain ⟨v, hv, hKernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hDetZero
      apply hv
      apply Matrix.mulVec_injective_iff.mpr hCols
      simpa using hKernel
    have hDetMem : A.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
      simpa only [Matrix.submatrix_apply, Function.Embedding.coe_refl, id_eq,
        Matrix.submatrix_id_id] using
        hA.det_mem (Function.Embedding.refl (Fin n))
    obtain ⟨s, hs⟩ := hDetMem
    cases s with
    | zero =>
        exfalso
        apply hDetNe
        simpa using hs.symm
    | neg =>
        rw [← hs]
        simp
    | pos =>
        rw [← hs]
        simp
  · intro hDet
    have hMatrix : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hDet
    refine IsUnimodular.ofConditions ?_ ?_
    · simpa using Matrix.rank_of_isUnit A hMatrix
    · intro cols
      let e : Equiv.Perm (Fin n) := cols.equivOfFiniteSelfEmbedding
      have hMinor :
          (A.submatrix id cols).det = (Equiv.Perm.sign e : ℤ) * A.det := by
        rw [← Function.Embedding.toEmbedding_equivOfFiniteSelfEmbedding cols]
        change (A.submatrix id (e : Fin n → Fin n)).det = _
        exact Matrix.det_permute' e A
      have hMinorUnit : IsUnit (A.submatrix id cols).det := by
        rw [hMinor]
        exact (Units.isUnit (Equiv.Perm.sign e)).mul hDet
      rcases Int.isUnit_iff.mp hMinorUnit with hOne | hNegOne
      · have hPosCast : (SignType.cast SignType.pos : ℤ) = (A.submatrix id cols).det := by
          simpa using hOne.symm
        exact ⟨SignType.pos, hPosCast⟩
      · have hNegCast : (SignType.cast SignType.neg : ℤ) = (A.submatrix id cols).det := by
          simpa using hNegOne.symm
        exact ⟨SignType.neg, hNegCast⟩

end Matrix

end
