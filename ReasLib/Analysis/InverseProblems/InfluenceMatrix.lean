/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Influence matrices and regularized residuals

A regularization matrix `R` maps data `d` to the reconstructed parameters
`R d`. Composing with the forward matrix `K` gives the influence matrix
`A = K R`, which maps data to fitted data. The signed residual is
`(A - I) d`, the fitted data minus the observations. An additive data
perturbation contributes its image under `A - I` to this residual.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

@[expose] public section

noncomputable section

universe u v

section RegularizedSolution

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {m : Type v}

/-- The regularized solution obtained by applying the regularization matrix to the data vector. -/
def regularizedSolution [Fintype m] [DecidableEq m]
    (R : Matrix m n ℝ) (d : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  R.toEuclideanLin d

/-- The defining formula for `regularizedSolution`. -/
@[simp] theorem regularizedSolution_eq [Fintype m] [DecidableEq m]
    (R : Matrix m n ℝ) (d : EuclideanSpace ℝ n) :
    regularizedSolution R d = R.toEuclideanLin d := by
  simp [regularizedSolution]

end RegularizedSolution

section InfluenceMatrix

variable {n : Type u} {m : Type v} [Fintype m]

/-- The influence matrix associated to a forward matrix and a regularization matrix. -/
def influenceMatrix (K : Matrix n m ℝ) (R : Matrix m n ℝ) : Matrix n n ℝ :=
  K * R

/-- The defining formula for `influenceMatrix`. -/
@[simp] theorem influenceMatrix_def (K : Matrix n m ℝ) (R : Matrix m n ℝ) :
    influenceMatrix K R = K * R := by
  simp [influenceMatrix]

end InfluenceMatrix

section RegularizedResidual

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The regularized residual associated to an influence matrix and the data vector. -/
def regularizedResidual (A : Matrix n n ℝ) (d : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (A - 1).toEuclideanLin d

/-- The defining formula for `regularizedResidual`. -/
@[simp] theorem regularizedResidual_eq (A : Matrix n n ℝ) (d : EuclideanSpace ℝ n) :
    regularizedResidual A d = (A - 1).toEuclideanLin d := by
  simp [regularizedResidual]

/-- The regularized residual of perturbed data is the original residual plus the
perturbation acted on by `A - 1`. -/
theorem regularizedResidual_add_eq (A : Matrix n n ℝ) (g noise : EuclideanSpace ℝ n) :
    regularizedResidual A (g + noise) =
      regularizedResidual A g + (A - 1).toEuclideanLin noise := by
  simpa only [regularizedResidual_eq] using (A - 1).toEuclideanLin.map_add g noise

end RegularizedResidual

section ResidualFactorization

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {m : Type v} [Fintype m] [DecidableEq m]

/-- For influence matrix `K * R`, the signed data residual is the forward prediction
of the regularized solution minus the data vector. -/
theorem regularizedResidual_influenceMatrix (K : Matrix n m ℝ) (R : Matrix m n ℝ)
    (d : EuclideanSpace ℝ n) :
    regularizedResidual (influenceMatrix K R) d =
      K.toEuclideanLin (regularizedSolution R d) - d := by
  apply WithLp.ofLp_injective
  simp only [regularizedResidual, influenceMatrix, regularizedSolution,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

end ResidualFactorization

end
