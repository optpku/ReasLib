module

public import ReasLib.Optimization.DFP.InverseUpdate.QuadraticForm
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-- The column-form inverse DFP update in Euclidean coordinates, using the self
outer product of the column H y in the subtractive correction. -/
noncomputable def dfpInverseUpdate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  H + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s -
    (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)

/-- For symmetric initial data, the Euclidean column formula agrees with the
finite-index inverse DFP update. -/
theorem dfpInverseUpdate_eq_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (s y : EuclideanSpace ℝ (Fin n)) :
    dfpInverseUpdate H s y = Matrix.inverseDFPUpdate H s.ofLp y.ofLp :=
  (Matrix.inverseDFPUpdate_eq_of_isSymm hH s.ofLp y.ofLp).symm
