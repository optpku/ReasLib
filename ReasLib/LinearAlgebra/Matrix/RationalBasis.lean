/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.EncodingSize
public import ReasLib.LinearAlgebra.Matrix.GeneratedLattice

/-!
# Rational bases and their lattices

A nonsingular rational matrix encodes a basis of real Euclidean space through its
columns. Its encoding size is the sum of the rational encoding sizes of its
entries, and its lattice consists of the integer linear combinations of its
columns. Right multiplication by a unimodular integer matrix produces another
basis of the same lattice.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 9.1.
-/

open Module
open scoped BigOperators Matrix

@[expose] public section

/-- A rational basis input for `ℝ^n`, encoded by the nonsingular square matrix whose columns are
the basis vectors in the standard coordinates. -/
structure RationalBasis (n : ℕ) where
  basisMatrix : Matrix (Fin n) (Fin n) ℚ
  nonsingular : IsUnit basisMatrix.det

namespace RationalBasis

/-- The Euclidean basis whose columns are the rational basis matrix encoded by `B`. -/
noncomputable def basis {n : ℕ} (B : RationalBasis n) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  euclideanBasisOfMatrix (B.basisMatrix.map (Rat.castHom ℝ)) <| by
    refine isUnit_iff_ne_zero.mpr ?_
    intro hzero
    apply B.nonsingular.ne_zero
    have hcast : (B.basisMatrix.det : ℝ) = 0 := by
      calc
        (B.basisMatrix.det : ℝ) = (B.basisMatrix.map (Rat.castHom ℝ)).det := by
          simpa using (Rat.cast_det B.basisMatrix)
        _ = 0 := hzero
    exact_mod_cast hcast

/-- The encoding size of a rational basis is the canonical matrix encoding size of its coordinate
matrix. -/
def encodingSize {n : ℕ} (B : RationalBasis n) : ℕ :=
  EncodingSize.rationalMatrix B.basisMatrix

/-- `B.encodingSize` is the canonical matrix encoding size of `B.basisMatrix`. -/
theorem encodingSize_eq {n : ℕ} (B : RationalBasis n) :
    B.encodingSize = EncodingSize.rationalMatrix B.basisMatrix :=
  rfl

/-- Expanding `B.encodingSize` gives the coordinatewise encoding-size sum. -/
theorem encodingSize_eq_sum {n : ℕ} (B : RationalBasis n) :
    B.encodingSize = ∑ i, ∑ j, EncodingSize.rational (B.basisMatrix i j) :=
  EncodingSize.rationalMatrix_eq_sum_entries B.basisMatrix

/-- The coordinate lattice of a rational basis is the integer span of the real casts of
the columns of its basis matrix. -/
noncomputable def generatedLattice {n : ℕ} (B : RationalBasis n) : Submodule ℤ (Fin n → ℝ) :=
  matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ))

/-- The real coordinate vector obtained by applying the basis matrix to the integer coefficients
`z`. -/
noncomputable def vector {n : ℕ} (B : RationalBasis n) (z : Fin n → ℤ) : Fin n → ℝ :=
  (B.basisMatrix.map (Rat.castHom ℝ)) *ᵥ fun i ↦ (z i : ℝ)

/-- A vector belongs to the coordinate lattice of `B` exactly when it is an integer linear
combination of the columns of the basis matrix. -/
theorem mem_generatedLattice_iff {n : ℕ} (B : RationalBasis n) (x : Fin n → ℝ) :
    x ∈ B.generatedLattice ↔ ∃ z : Fin n → ℤ, x = B.vector z :=
  mem_matrix_generated_lattice_iff

/-- Every integer coefficient vector produces a point of the coordinate lattice. -/
theorem vector_mem_generatedLattice {n : ℕ} (B : RationalBasis n) (z : Fin n → ℤ) :
    B.vector z ∈ B.generatedLattice :=
  (B.mem_generatedLattice_iff _).2 ⟨z, rfl⟩

end RationalBasis

/-- The vectors of a rational
basis are the Euclidean images of its matrix columns. -/
lemma RationalBasis.inputBasis_apply_eq_col {n : ℕ} (B : RationalBasis n) (j : Fin n) :
    B.basis j = WithLp.toLp 2 ((B.basisMatrix.map (Rat.castHom ℝ)).col j) := by
  -- Unfold only the basis wrapper and use the established matrix-column computation rule.
  unfold RationalBasis.basis
  exact euclideanBasisOfMatrix_apply_eq_col
    (B.basisMatrix.map (Rat.castHom ℝ)) _ j

/-- The basis attached to a
rational matrix spans its matrix-generated lattice. -/
lemma RationalBasis.inputBasis_span {n : ℕ} (B : RationalBasis n) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
      Submodule.span ℤ (Set.range B.basis) := by
  -- Transport the coordinate-column span to Euclidean space.
  rw [image_span_cols_eq_euclidean_span_cols]
  -- Identify the transported columns with the vectors of `B.basis`.
  have hRange :
      Set.range ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘
          (B.basisMatrix.map (Rat.castHom ℝ)).col) =
        Set.range B.basis := by
    apply congrArg Set.range
    funext j
    exact (B.inputBasis_apply_eq_col j).symm
  rw [hRange]

/-- A unimodular integral
right change of a rational basis matrix remains nonsingular over `ℝ`. -/
lemma RationalBasis.unimodularChange_isUnit_det {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) :
    IsUnit
      (((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).det) := by
  -- First preserve determinant units over `ℚ`, then transport the product determinant to `ℝ`.
  have hUQ : IsUnit (U.map (Int.castRingHom ℚ)).det := by
    have hdet : ((U.det : ℤ) : ℚ) = (U.map (Int.castRingHom ℚ)).det := by
      exact Int.cast_det U
    rw [← hdet]
    exact hU.map (Int.castRingHom ℚ)
  have hProduct : IsUnit (B.basisMatrix * U.map (Int.castRingHom ℚ)).det := by
    rw [Matrix.det_mul]
    exact B.nonsingular.mul hUQ
  have hdet :
      (((B.basisMatrix * U.map (Int.castRingHom ℚ)).det : ℚ) : ℝ) =
        ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).det := by
    exact Rat.cast_det (B.basisMatrix * U.map (Int.castRingHom ℚ))
  rw [← hdet]
  exact hProduct.map (Rat.castHom ℝ)

/-- The Euclidean basis obtained
from a rational basis by a unimodular integral right change. -/
noncomputable def RationalBasis.basisAfterUnimodular {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  euclideanBasisOfMatrix
    ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ))
    (B.unimodularChange_isUnit_det U hU)

/-- Evaluation of a
unimodularly changed basis is evaluation of the corresponding matrix column. -/
lemma RationalBasis.basisAfterUnimodular_apply {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (j : Fin n) :
    B.basisAfterUnimodular U hU j =
      WithLp.toLp 2
        (((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).col j) := by
  -- Apply the established computation rule for a Euclidean matrix basis.
  exact euclideanBasisOfMatrix_apply_eq_col _ _ j

/-- A unimodular integral
right change preserves the lattice spanned by a rational basis. -/
lemma RationalBasis.basisAfterUnimodular_span {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
      Submodule.span ℤ (Set.range (B.basisAfterUnimodular U hU)) := by
  -- A unimodular right change preserves the coordinate lattice.
  have hOriginal : IsUnit (B.basisMatrix.map (Rat.castHom ℝ)).det := by
    have hdet : ((B.basisMatrix.det : ℚ) : ℝ) =
        (B.basisMatrix.map (Rat.castHom ℝ)).det := by
      exact Rat.cast_det B.basisMatrix
    rw [← hdet]
    exact B.nonsingular.map (Rat.castHom ℝ)
  have hCast :
      (U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        U.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.map_apply]
    exact_mod_cast rfl
  have hMatrix :
      (B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        B.basisMatrix.map (Rat.castHom ℝ) * U.map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul, hCast]
  have hLattice :
      matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        matrix_generated_lattice
          ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) := by
    apply (span_cols_eq_iff_exists_unimodular_right_mul _ _ hOriginal).2
    exact ⟨U, hU, hMatrix⟩
  -- Transport both matrix column lattices to Euclidean space and identify the changed columns.
  rw [hLattice, image_span_cols_eq_euclidean_span_cols]
  have hRange :
      Set.range
          ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘
            ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).col) =
        Set.range (B.basisAfterUnimodular U hU) := by
    apply congrArg Set.range
    funext j
    exact (B.basisAfterUnimodular_apply U hU j).symm
  rw [hRange]
