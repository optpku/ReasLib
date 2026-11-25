module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

public section

open scoped BigOperators

namespace Matrix.PosSemidef

/-- A positive-semidefinite scalar matrix remains nonnegative after summing
its quadratic form over all coordinates of a finite-dimensional vector. -/
lemma sum_coordinate_quadratic_nonneg {m : ℕ} {I : Type*}
    [Fintype I] (M : Matrix I I ℝ) (hM : M.PosSemidef)
    (Z : I → Fin m → ℝ) :
    0 ≤ ∑ a : Fin m, ∑ i, ∑ j, M i j * Z i a * Z j a := by
  -- Apply the scalar PSD inequality to each Euclidean coordinate.
  classical
  apply Finset.sum_nonneg
  intro a ha
  have hcoordinate := hM.dotProduct_mulVec_nonneg (fun i ↦ Z i a)
  -- Expanding the matrix-vector product identifies the scalar quadratic form.
  simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm] using hcoordinate

end Matrix.PosSemidef
