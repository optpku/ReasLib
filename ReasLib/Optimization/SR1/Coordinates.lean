module

public import ReasLib.Optimization.SR1

@[expose] public noncomputable section
variable {n : ℕ}

/-- The SR1 residual vector `y - B.mulVec s` used in the Chapter 5 SR1 formulas. -/
def sr1Residual (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y - Matrix.toEuclideanLin B s

/-- The Chapter 5 symmetric rank-one inverse-Hessian update
`H + (dotProduct (sr1Residual H y s) y)⁻¹ •
  Matrix.vecMulVec (sr1Residual H y s) (sr1Residual H y s)`. -/
def sr1Update (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  H + (dotProduct (sr1Residual H y s) y)⁻¹ •
    Matrix.vecMulVec (sr1Residual H y s) (sr1Residual H y s)
