module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Matrix

variable {m n : ℕ}

/-- For a Jacobian matrix `J`, right-hand side vector `g`, and damping parameter `μ`, a
Levenberg–Marquardt step `s` satisfies the regularized normal equation
`(Jᵀ * J + μ • 1).mulVec s = -g`. In nonlinear least squares the right-hand side vector is
`g = Jᵀ.mulVec r` for the residual vector `r`. -/
def solvesLevenbergMarquardtNormalEquation
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (μ : ℝ) (s : Fin n → ℝ) : Prop :=
  (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -g

/-- A step satisfies the Levenberg–Marquardt normal equation if and only if multiplication by
the regularized Gram matrix sends the step to `-g`. -/
@[simp] theorem solvesLevenbergMarquardtNormalEquation_iff
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    solvesLevenbergMarquardtNormalEquation J g μ s ↔
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -g :=
  Iff.rfl

/-- In the least-squares specialization `g = Jᵀ.mulVec r`, the Levenberg–Marquardt normal
equation sends the step to the negated transposed Jacobian applied to the residual vector `r`. -/
@[simp] theorem solvesLevenbergMarquardtNormalEquation_residual_iff
    (J : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ s ↔
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -(Jᵀ.mulVec r) :=
  Iff.rfl

end
