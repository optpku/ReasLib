/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Secant
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Huang inverse quasi-Newton updates

The Huang update adds two outer products to an inverse Hessian
approximation `H`, with left factors `s` and `H y`. The right factors
`u` and `v` are linear combinations of `s` and `Hᵀ y`. The conditions
`uᵀ y = ρ` and `vᵀ y = -1` make the updated matrix send `y` to `ρ • s`.
For symmetric `H`, both right factors can be expressed using `H y`.
-/

public section

noncomputable section

namespace QuasiNewton.Huang

variable {n : ℕ}

/-- A Huang auxiliary vector is the linear combination `a • s + b • Hᵀ y` of the step
and the transpose action on the secant vector. -/
@[expose] def aux (a b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  a • s + b • H.transpose.toEuclideanLin y

/-- The Huang auxiliary vector evaluates to the sum of the scaled step and the scaled
transpose action. -/
theorem aux_eq (a b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) :
    aux a b H s y = a • s + b • H.transpose.toEuclideanLin y := rfl

/-- The raw Huang inverse-Hessian update adds the outer products `s uᵀ` and `(H y) vᵀ`
to `H`, using independent coefficient pairs for `u` and `v`. -/
@[expose] def update (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (a11 a12 a21 a22 : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H + Matrix.vecMulVec s.ofLp (aux a11 a12 H s y).ofLp +
    Matrix.vecMulVec (H.toEuclideanLin y).ofLp (aux a21 a22 H s y).ofLp

/-- The Huang update is the sum of the old matrix and the two outer products obtained
from the specified coefficient pairs. -/
theorem update_eq (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (a11 a12 a21 a22 : ℝ) :
    update H s y a11 a12 a21 a22 =
      H + Matrix.vecMulVec s.ofLp (aux a11 a12 H s y).ofLp +
        Matrix.vecMulVec (H.toEuclideanLin y).ofLp (aux a21 a22 H s y).ofLp := rfl

/-- A matrix `Hnext` is a Huang update of `H` along `s, y` with parameter `ρ` if it
has the raw update formula for coefficients whose auxiliary vectors satisfy
`uᵀ y = ρ` and `vᵀ y = -1`. -/
@[expose] def IsUpdate (H Hnext : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : Prop :=
  ∃ a11 a12 a21 a22,
    Hnext = update H s y a11 a12 a21 a22 ∧
      dotProduct (aux a11 a12 H s y).ofLp y.ofLp = ρ ∧
      dotProduct (aux a21 a22 H s y).ofLp y.ofLp = -1

/-- Admissibility is equivalent to the existence of four coefficients giving the update
formula and the two prescribed dot products with `y`. -/
theorem isUpdate_iff (H Hnext : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    IsUpdate H Hnext s y ρ ↔
      ∃ a11 a12 a21 a22,
        Hnext = update H s y a11 a12 a21 a22 ∧
          dotProduct (aux a11 a12 H s y).ofLp y.ofLp = ρ ∧
          dotProduct (aux a21 a22 H s y).ofLp y.ofLp = -1 := Iff.rfl

/-- Coefficients satisfying `uᵀ y = ρ` and `vᵀ y = -1` make the raw operation an
admissible Huang update with parameter `ρ`. -/
theorem isUpdate_update (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 ρ : ℝ)
    (hu : dotProduct (aux a11 a12 H s y).ofLp y.ofLp = ρ)
    (hv : dotProduct (aux a21 a22 H s y).ofLp y.ofLp = -1) :
    IsUpdate H (update H s y a11 a12 a21 a22) s y ρ :=
  ⟨a11, a12, a21, a22, rfl, hu, hv⟩

/-- Applying the raw Huang update to `y` gives `H y + (uᵀ y) • s + (vᵀ y) • H y`
for arbitrary coefficients. -/
theorem update_mulVec_expand (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 : ℝ) :
    (update H s y a11 a12 a21 a22).mulVec y.ofLp =
      H.mulVec y.ofLp +
        dotProduct (aux a11 a12 H s y).ofLp y.ofLp • s.ofLp +
        dotProduct (aux a21 a22 H s y).ofLp y.ofLp • H.mulVec y.ofLp := by
  simp only [update_eq, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- With `uᵀ y = ρ` and `vᵀ y = -1`, the raw Huang update sends the coordinates
of `y` to the coordinates of `ρ • s`. -/
theorem update_mulVec (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 ρ : ℝ)
    (hu : dotProduct (aux a11 a12 H s y).ofLp y.ofLp = ρ)
    (hv : dotProduct (aux a21 a22 H s y).ofLp y.ofLp = -1) :
    (update H s y a11 a12 a21 a22).mulVec y.ofLp = (ρ • s).ofLp := by
  rw [update_mulVec_expand, hu, hv, WithLp.ofLp_smul, neg_one_smul, add_comm (H.mulVec y.ofLp),
    add_assoc, add_neg_cancel, add_zero]

/-- With `uᵀ y = ρ` and `vᵀ y = -1`, the operator associated to the raw Huang update
satisfies the inverse-Hessian secant equation with target `ρ • s`. -/
theorem update_satisfiesQuasiNewtonEquation (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 ρ : ℝ)
    (hu : dotProduct (aux a11 a12 H s y).ofLp y.ofLp = ρ)
    (hv : dotProduct (aux a21 a22 H s y).ofLp y.ofLp = -1) :
    satisfiesQuasiNewtonEquation (update H s y a11 a12 a21 a22).toEuclideanLin y (ρ • s) :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mpr (update_mulVec H s y a11 a12 a21 a22 ρ hu hv)

/-- An admissible Huang update satisfies the inverse-Hessian secant equation with
scaled target `ρ • s`. -/
theorem IsUpdate.satisfiesQuasiNewtonEquation
    {H Hnext : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (h : IsUpdate H Hnext s y ρ) :
    _root_.satisfiesQuasiNewtonEquation Hnext.toEuclideanLin y (ρ • s) := by
  rcases h with ⟨a11, a12, a21, a22, rfl, hu, hv⟩
  exact update_satisfiesQuasiNewtonEquation H s y a11 a12 a21 a22 ρ hu hv

/-- An admissible Huang update maps the coordinate vector of `y` to that of `ρ • s`. -/
theorem IsUpdate.mulVec
    {H Hnext : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (h : IsUpdate H Hnext s y ρ) :
    Hnext.mulVec y.ofLp = (ρ • s).ofLp :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp h.satisfiesQuasiNewtonEquation

/-- If `H` is symmetric, both auxiliary vectors in the Huang update use the action of
`H` on `y` in place of the transpose action. -/
theorem update_eq_of_isSymm
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Matrix.IsSymm H)
    (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 : ℝ) :
    update H s y a11 a12 a21 a22 =
      H + Matrix.vecMulVec s.ofLp (a11 • s + a12 • H.toEuclideanLin y).ofLp +
        Matrix.vecMulVec (H.toEuclideanLin y).ofLp (a21 • s + a22 • H.toEuclideanLin y).ofLp := by
  simp only [update_eq, aux_eq, hH.eq]

end QuasiNewton.Huang
