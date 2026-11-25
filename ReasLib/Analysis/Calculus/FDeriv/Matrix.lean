module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs

namespace EuclideanSpace

/-- The matrix of the total Fréchet derivative `fderiv ℝ F x` of a real Euclidean self-map
in the standard orthonormal basis. It is zero when `F` is not differentiable at `x`. -/
public noncomputable abbrev fderivMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ F x)

end EuclideanSpace
