module

public import ReasLib.InformationTheory.EncodingSize
public import ReasLib.LinearAlgebra.Matrix.GeneratedLattice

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

end RationalBasis
