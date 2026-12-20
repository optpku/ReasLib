/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.PositiveDefinite
public import ReasLib.Optimization.BFGS.HessianUpdate.Coordinates

import Mathlib.Tactic

/-!
# The inverse Broyden family in coordinates

An affine combination of the DFP and BFGS inverse updates admits a
rank-one correction formula relative to either endpoint. For symmetric
input the update remains symmetric, and with nonzero secant denominators
it sends the gradient difference to the displacement. Positive
definiteness is preserved for a positive-definite input, positive
curvature, and a parameter in the unit interval.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section
open Matrix
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- Chapter05 Definition 5.2-extra-1: on the source denominator domain
`dotProduct s y ≠ 0` and `dotProduct y (H.mulVec y) ≠ 0`, the inverse-Hessian Broyden class
update is the weighted combination
`(1 - φ) • dfpInverseUpdate H s y + φ • bfgsInverseUpdate H s y`. When `0 ≤ φ ≤ 1`, this is
the Broyden convex class. -/
def broydenClassInverseUpdate (H : MatrixN) (s y : Point) (φ : ℝ) : MatrixN :=
  dsimp% only [Broyden.inverseUpdate] (Broyden.inverseUpdate H s y φ)

/-- The Broyden class can be written as `dfpInverseUpdate H s y + φ • v vᵀ`. -/
theorem broydenClassInverseUpdate_eq_dfpInverseUpdate_add
    (H : MatrixN) (hH : Matrix.IsSymm H) (s y : Point) (φ : ℝ) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    broydenClassInverseUpdate H s y φ =
      dfpInverseUpdate H s y
        + φ • Matrix.vecMulVec
            (broydenClassDirection H s y)
            (broydenClassDirection H s y) := by
  -- Rewrite the BFGS summand through the imported `dfp + v vᵀ` bridge.
  rw [broydenClassInverseUpdate,
    bfgsInverseUpdate_eq_dfpInverseUpdate_add_broydenClassDirection H hH s y hsy hyHy]
  -- Collect the two `dfpInverseUpdate` coefficients and the remaining rank-one term.
  ext i j
  simp [sub_eq_add_neg]
  ring

/-- The Broyden class can also be written as `bfgsInverseUpdate H s y + (φ - 1) • v vᵀ`. -/
theorem broydenClassInverseUpdate_eq_bfgsInverseUpdate_add
    (H : MatrixN) (hH : Matrix.IsSymm H) (s y : Point) (φ : ℝ) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    broydenClassInverseUpdate H s y φ =
      bfgsInverseUpdate H s y
        + (φ - 1) •
            Matrix.vecMulVec
              (broydenClassDirection H s y)
              (broydenClassDirection H s y) := by
  -- Route correction: expand first through the already normalized `dfp + v vᵀ` form.
  rw [broydenClassInverseUpdate_eq_dfpInverseUpdate_add H hH s y φ hsy hyHy,
    bfgsInverseUpdate_eq_dfpInverseUpdate_add_broydenClassDirection H hH s y hsy hyHy]
  -- The remaining algebra is just regrouping the `v vᵀ` coefficient.
  ext i j
  simp [sub_eq_add_neg]
  ring

/-- Expanding `dfpInverseUpdate` gives the explicit rank-two formula
`H + (sᵀ y)⁻¹ • s sᵀ - (yᵀ H y)⁻¹ • (H y) (H y)ᵀ + φ • v vᵀ`. -/
theorem broydenClassInverseUpdate_eq_explicit
    (H : MatrixN) (hH : Matrix.IsSymm H) (s y : Point) (φ : ℝ) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    broydenClassInverseUpdate H s y φ =
      H
        + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s
        - (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)
        + φ • Matrix.vecMulVec
            (broydenClassDirection H s y)
            (broydenClassDirection H s y) := by
  -- Expand the DFP base update and keep the Broyden rank-one correction unchanged.
  rw [broydenClassInverseUpdate_eq_dfpInverseUpdate_add H hH s y φ hsy hyHy, dfpInverseUpdate]

/-- Helper for Chapter05 Definition 5.2-extra-1: the DFP inverse update satisfies the inverse
secant equation whenever its two source denominators are nonzero. -/
theorem dfpInverseUpdate_mulVec
    (H : MatrixN) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    (dfpInverseUpdate H s y).mulVec y = s :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp
    (dfpInverseUpdate_satisfiesQuasiNewtonEquation H s y hsy hyHy)

/-- Helper for Chapter05 Definition 5.2-extra-1: the symmetrized outer-product sum
`u vᵀ + v uᵀ` is symmetric. -/
theorem pairOuter_add_swap_isSymm (u v : Point) :
    Matrix.IsSymm (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := by
  -- Swap the two entries across the transpose; the two summands exchange places.
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp [Matrix.vecMulVec_apply, add_comm, mul_comm]

/-- Helper for Chapter05 Definition 5.2-extra-1: every self-outer-product `u uᵀ` is symmetric. -/
theorem outerSelf_isSymm (u : Point) :
    Matrix.IsSymm (Matrix.vecMulVec u u) := by
  -- The two transposed entries coincide because they are the same scalar product.
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- For symmetric `H`, the inverse-Hessian Broyden class update is symmetric for every `φ`. -/
theorem broydenClassInverseUpdate_isSymm
    {H : MatrixN} (hH : Matrix.IsSymm H) (s y : Point) (φ : ℝ) :
    Matrix.IsSymm (broydenClassInverseUpdate H s y φ) :=
  Broyden.inverseUpdate_isSymm hH s y φ

/-- A nonzero curvature pairing `dotProduct s y` forces the secant vector `y` to be nonzero. -/
theorem right_ne_zero_of_dotProduct_ne_zero {s y : Point} (hsy : dotProduct s y ≠ 0) :
    y ≠ 0 := by
  -- If `y = 0`, then the curvature pairing `sᵀ y` vanishes as well.
  intro hy
  apply hsy
  simp [hy]

/-- A positive-definite matrix has nonvanishing quadratic form on every nonzero vector. -/
theorem posDef_dotProduct_mulVec_ne_zero
    {H : MatrixN} (hH : H.PosDef) {y : Point} (hy : y ≠ 0) :
    dotProduct y (H.mulVec y) ≠ 0 := by
  -- Positive definiteness gives strict positivity of the quadratic form on every nonzero vector.
  have hy' : y.ofLp ≠ 0 := by
    simpa using hy
  exact ne_of_gt <| by
    simpa using hH.dotProduct_mulVec_pos hy'

/-- Helper for Chapter05 Definition 5.2-extra-1: the DFP quadratic form is the completed square
against `H` plus the secant rank-one correction. -/
theorem dfpInverseUpdate_dotProduct_mulVec_eq_completedSquare
    (H : MatrixN) (s y x : Point) (hHsymm : Matrix.IsSymm H) (hsy : dotProduct s y ≠ 0)
    (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    let α := dotProduct x (H.mulVec y) / dotProduct y (H.mulVec y)
    dotProduct x ((dfpInverseUpdate H s y).mulVec x) =
      dotProduct (x - α • y) (H.mulVec (x - α • y))
        + (dotProduct s x)^2 / dotProduct s y := by
  have _ : dotProduct s y ≠ 0 := hsy
  let α := dotProduct x (H.mulVec y) / dotProduct y (H.mulVec y)
  have hxy : dotProduct y (H.mulVec x) = dotProduct x (H.mulVec y) := by
    -- Symmetry lets us move `H` between the two slots of the quadratic form.
    simpa [hHsymm.eq] using Matrix.dotProduct_transpose_mulVec H y x
  have hLhs :
      dotProduct x ((dfpInverseUpdate H s y).mulVec x) =
        dotProduct x (H.mulVec x)
          + (dotProduct s x)^2 / dotProduct s y
          - (dotProduct x (H.mulVec y))^2 / dotProduct y (H.mulVec y) := by
    -- Evaluate the two rank-one DFP corrections on `x`.
    simp [dfpInverseUpdate, sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm, div_eq_mul_inv, pow_two,
      mul_comm, mul_assoc]
  have hRhs :
      dotProduct (x - α • y) (H.mulVec (x - α • y)) =
        dotProduct x (H.mulVec x)
          - (dotProduct x (H.mulVec y))^2 / dotProduct y (H.mulVec y) := by
    -- Expand the completed square and identify the two cross terms using symmetry of `H`.
    have hMul :
        H.mulVec (x - α • y) = H.mulVec x - α • H.mulVec y := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg WithLp.ofLp ((Matrix.toEuclideanLin H).map_sub x (α • y))
    calc
      dotProduct (x - α • y) (H.mulVec (x - α • y))
          = dotProduct (x - α • y) (H.mulVec x - α • H.mulVec y) := by
              rw [hMul]
      _ = dotProduct x (H.mulVec x)
            - α * dotProduct x (H.mulVec y)
            - α * dotProduct y (H.mulVec x)
            + α ^ (2 : ℕ) * dotProduct y (H.mulVec y) := by
            simp [dotProduct_smul, smul_dotProduct, sub_eq_add_neg, pow_two, mul_comm]
            ring_nf
      _ = dotProduct x (H.mulVec x)
            - (dotProduct x (H.mulVec y))^2 / dotProduct y (H.mulVec y) := by
            rw [hxy]
            unfold α
            field_simp [hyHy]
            ring_nf
  -- Both sides are now written in the same quadratic-form normal form.
  calc
    dotProduct x ((dfpInverseUpdate H s y).mulVec x)
        = dotProduct x (H.mulVec x)
            + (dotProduct s x)^2 / dotProduct s y
            - (dotProduct x (H.mulVec y))^2 / dotProduct y (H.mulVec y) := hLhs
    _ = dotProduct (x - α • y) (H.mulVec (x - α • y))
          + (dotProduct s x)^2 / dotProduct s y := by
          rw [hRhs]
          ring_nf

/-- Helper for Chapter05 Definition 5.2-extra-1: positive definiteness of `H` and positive
curvature imply positive definiteness of the DFP inverse update. -/
theorem dfpInverseUpdate_posDef_of_posDef_of_curvature_local
    (H : MatrixN) (hH : H.PosDef) (s y : Point) (hcurv : 0 < dotProduct s y) :
    (dfpInverseUpdate H s y).PosDef :=
  dfpInverseUpdate_posDef_of_posDef_of_curvature H hH s y hcurv

/-- If `H` is positive definite, the curvature condition holds, and `φ ∈ [0, 1]`, then the
Broyden convex class update is positive definite. -/
theorem broydenClassInverseUpdate_posDef
    (H : MatrixN) (hH : H.PosDef) (s y : Point) (φ : ℝ)
    (hφ : 0 ≤ φ ∧ φ ≤ 1) (hcurv : 0 < dotProduct s y) :
    (broydenClassInverseUpdate H s y φ).PosDef :=
  broydenClassInverseUpdate_posDef_of_nonnegativeParameter H hH s y φ hφ.1 hcurv

/-- The Broyden class satisfies the inverse-form quasi-Newton equation
`Hₖ₊₁ y = s` for every `φ` once the secant denominators are nonzero. -/
theorem broydenClassInverseUpdate_mulVec
    (H : MatrixN) (s y : Point) (φ : ℝ)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    (broydenClassInverseUpdate H s y φ).mulVec y = s :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp
    (Broyden.inverseUpdate_satisfiesSecant H s y φ hsy hyHy)
