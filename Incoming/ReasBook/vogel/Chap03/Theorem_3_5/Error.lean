/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.QuadraticError

/-!
# Quadratic approximation error

The displacement subtracts the candidate obtained by applying the negative total
inverse of `A` to `b`. When `A` is positive definite, the candidate solves
`A x = -b` and minimizes the affine quadratic, and the scalar error is the
`A`-energy norm of the displacement.
-/

universe u

/- vogel | Chap03.Theorem_3_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Theorem_3_5.Error -/
#check (_root_.Matrix.QuadraticError.displacement :
  ∀ {n : Type u} [Fintype n] [DecidableEq n],
    Matrix n n ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n → EuclideanSpace ℝ n)

#check (_root_.Matrix.QuadraticError.energyNorm :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
    EuclideanSpace ℝ n → A.PosDef → EuclideanSpace ℝ n → ℝ)

#check (_root_.Matrix.QuadraticError.displacement_eq_sub :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (b f : EuclideanSpace ℝ n),
    Matrix.QuadraticError.displacement A b f = f - A.quadraticMinimizer b)

#check (_root_.Matrix.QuadraticError.energyNorm_eq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (hA : A.PosDef) (f : EuclideanSpace ℝ n),
    Matrix.QuadraticError.energyNorm A b hA f = Matrix.energyNorm A hA
      (Matrix.QuadraticError.displacement A b f))
