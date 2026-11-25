module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

public section

namespace Matrix.PosSemidef

/-- A nonnegative real linear combination of positive semidefinite matrices is positive
semidefinite. -/
theorem nonneg_smul_add {ι : Type*} (A B : Matrix ι ι ℝ)
    (a b : ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • A + b • B).PosSemidef := by
  exact (hA.smul ha).add (hB.smul hb)

end Matrix.PosSemidef
