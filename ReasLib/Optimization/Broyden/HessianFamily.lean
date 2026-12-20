/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.CoordinateFamily

import Mathlib.Tactic

/-!
# The Hessian-form Broyden family

The Hessian-form family combines the BFGS and dual DFP Hessian updates, with
BFGS at parameter zero and DFP at parameter one. For symmetric inputs and
suitable secant denominators, this combination is the BFGS update plus a
parameter times the outer product of a correction vector orthogonal to the step.

The family satisfies the Hessian secant equation for every real parameter
when the two secant denominators are nonzero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section
open Matrix
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- The Hessian-form Broyden correction vector
`w = (sᵀ B s)^(1 / 2) • ((sᵀ y)⁻¹ • y - (sᵀ B s)⁻¹ • B.mulVec s)` from `(5.2.15)`,
used below on the source denominator domain `dotProduct s y ≠ 0` and
`0 < dotProduct s (B.mulVec s)`. -/
def broydenClassHessianDirection (B : MatrixN) (s y : Point) : Point :=
  Real.sqrt (dotProduct s (B.mulVec s)) •
    ((dotProduct s y)⁻¹ • y - (dotProduct s (B.mulVec s))⁻¹ • B.toEuclideanLin s)

/-- Expanding `broydenClassHessianDirection` recovers the source formula `(5.2.15)`. -/
theorem broydenClassHessianDirection_eq (B : MatrixN) (s y : Point) :
    broydenClassHessianDirection B s y =
      Real.sqrt (dotProduct s (B.mulVec s)) •
        ((dotProduct s y)⁻¹ • y - (dotProduct s (B.mulVec s))⁻¹ • B.toEuclideanLin s) := by
  rfl

/-- The outer-product form of the Hessian-form Broyden update
`B + (sᵀ y)⁻¹ • y yᵀ - (sᵀ B s)⁻¹ • (B s) (B s)ᵀ + θ • w wᵀ`.
In the symmetric Hessian setting of `(5.2.14)`, this agrees with the source sandwich term
`B * (s sᵀ) * B`. -/
def broydenClassHessianExplicitUpdate (B : MatrixN) (s y : Point) (θ : ℝ) : MatrixN :=
  B
    + (dotProduct s y)⁻¹ • Matrix.vecMulVec y y
    - (dotProduct s (B.mulVec s))⁻¹ • Matrix.vecMulVec (B.mulVec s) (B.mulVec s)
    + θ •
        Matrix.vecMulVec
          (broydenClassHessianDirection B s y)
          (broydenClassHessianDirection B s y)

/-- The source-facing Hessian-form Broyden class `(5.2.11)` is the weighted combination
`θ • B_{k+1}^{DFP} + (1 - θ) • B_{k+1}^{BFGS}`, realized here by the canonical
Chapter 5 Hessian-side owners `dfpDualHessianUpdate` and `bfgsHessianUpdate`. -/
def broydenClassHessianUpdate (B : MatrixN) (s y : Point) (θ : ℝ) : MatrixN :=
  θ • dfpDualHessianUpdate B s y + (1 - θ) • bfgsHessianUpdate B s y

/-- Helper for Chapter05 Definition 5.2-extra-1: under symmetry of `B`, the canonical BFGS
Hessian update has the outer-product base form from `(5.2.14)`. -/
theorem bfgsHessianUpdate_eq_explicitBase
    (B : MatrixN) (hB : Matrix.IsSymm B) (s y : Point) :
    bfgsHessianUpdate B s y =
      B + (dotProduct s y)⁻¹ • Matrix.vecMulVec y y
        - (dotProduct s (B.mulVec s))⁻¹ • Matrix.vecMulVec (B.mulVec s) (B.mulVec s) := by
  -- Rewrite the symmetric sandwich term as the outer product of `B s` with itself.
  rw [bfgsHessianUpdate, symmetricSandwich_eq_rankOneOfMulVec hB s]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]

/-- Helper for Chapter05 Definition 5.2-extra-1: after swapping `(s, y)` in the inverse-side
rank-one bridge, the dual DFP Hessian update is `bfgsHessianUpdate B s y + w wᵀ`. -/
theorem dfpDualHessianUpdate_eq_bfgsHessianUpdate_add_hessianDirection
    (B : MatrixN) (hB : Matrix.IsSymm B) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hsBs : 0 < dotProduct s (B.mulVec s)) :
    dfpDualHessianUpdate B s y =
      bfgsHessianUpdate B s y
        + Matrix.vecMulVec
            (broydenClassHessianDirection B s y)
            (broydenClassHessianDirection B s y) := by
  have hSwap :
      bfgsInverseUpdate B y s =
        dfpInverseUpdate B y s
          + Matrix.vecMulVec
              (broydenClassDirection B y s)
              (broydenClassDirection B y s) := by
    simpa [dotProduct_comm] using
      bfgsInverseUpdate_eq_dfpInverseUpdate_add_broydenClassDirection
        B hB y s (by simpa [dotProduct_comm] using hsy) hsBs
  have hBase : dfpInverseUpdate B y s = bfgsHessianUpdate B s y := by
    -- The swapped DFP base is exactly the symmetric BFGS Hessian explicit formula.
    simpa [dfpInverseUpdate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      (bfgsHessianUpdate_eq_explicitBase B hB s y).symm
  have hDirection :
      broydenClassDirection B y s = broydenClassHessianDirection B s y := by
    -- Swapping the secant data also swaps the correction-direction owner definition.
    simp [broydenClassDirection, broydenClassHessianDirection, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  -- Translate the inverse-side bridge term-by-term into the Hessian-side owners.
  calc
    dfpDualHessianUpdate B s y = bfgsInverseUpdate B y s := by
      rw [dfpDualHessianUpdate_eq_bfgsInverseUpdate]
    _ = dfpInverseUpdate B y s
          + Matrix.vecMulVec
              (broydenClassDirection B y s)
              (broydenClassDirection B y s) := hSwap
    _ = bfgsHessianUpdate B s y
          + Matrix.vecMulVec
              (broydenClassHessianDirection B s y)
              (broydenClassHessianDirection B s y) := by
          rw [hBase, hDirection]

/-- Setting `θ = 1` in the Hessian-form Broyden class `(5.2.11)` recovers the
canonical DFP Hessian-side owner `dfpDualHessianUpdate`. -/
theorem broydenClassHessianUpdate_one_eq_dfpDualHessianUpdate
    (B : MatrixN) (s y : Point) :
    broydenClassHessianUpdate B s y 1 = dfpDualHessianUpdate B s y := by
  -- Substitute `θ = 1` into the defining Hessian-form convex combination.
  simp [broydenClassHessianUpdate]

/-- Setting `θ = 0` in the Hessian-form Broyden class `(5.2.11)` recovers the
canonical BFGS Hessian-side owner `bfgsHessianUpdate`. -/
theorem broydenClassHessianUpdate_zero_eq_bfgsHessianUpdate
    (B : MatrixN) (s y : Point) :
    broydenClassHessianUpdate B s y 0 = bfgsHessianUpdate B s y := by
  -- Substitute `θ = 0` into the defining Hessian-form convex combination.
  simp [broydenClassHessianUpdate]

/-- In the symmetric Hessian setting of the source, on the denominator domain
`dotProduct s y ≠ 0` and `0 < dotProduct s (B.mulVec s)`, the source-facing Hessian-form
Broyden class `(5.2.11)` agrees with the outer-product version of the explicit rank-two
formula `(5.2.14)`. -/
theorem broydenClassHessianUpdate_eq_explicitUpdate
    (B : MatrixN) (hB : Matrix.IsSymm B) (s y : Point) (θ : ℝ) (hsy : dotProduct s y ≠ 0)
    (hsBs : 0 < dotProduct s (B.mulVec s)) :
    broydenClassHessianUpdate B s y θ =
      broydenClassHessianExplicitUpdate B s y θ := by
  -- Rewrite the DFP endpoint through the swapped inverse-side rank-one bridge.
  rw [broydenClassHessianUpdate,
    dfpDualHessianUpdate_eq_bfgsHessianUpdate_add_hessianDirection B hB s y hsy hsBs,
    bfgsHessianUpdate_eq_explicitBase B hB s y, broydenClassHessianExplicitUpdate]
  -- The remaining algebra is the same coefficient collection as on the inverse side.
  ext i j
  simp [sub_eq_add_neg]
  ring

/-- The Hessian-form Broyden correction vector is orthogonal to `s` when the secant
denominators are well-defined. -/
theorem broydenClassHessianDirection_dotProduct_left
    (B : MatrixN) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hsBs : 0 < dotProduct s (B.mulVec s)) :
    dotProduct (broydenClassHessianDirection B s y) s = 0 := by
  -- Expand the Hessian-side direction and cancel the two normalized unit pairings with `s`.
  simp [broydenClassHessianDirection, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct_sub, dotProduct_smul, dotProduct_comm, hsy, hsBs.ne']

/-- The Hessian-form Broyden class update satisfies the Hessian-form quasi-Newton equation
`Bₖ₊₁ s = y` for every parameter `θ` once the ordinary secant denominators are nonzero. -/
theorem broydenClassHessianUpdate_mulVec
    (B : MatrixN) (s y : Point) (θ : ℝ) (hsy : dotProduct s y ≠ 0)
    (hsBs : dotProduct s (B.mulVec s) ≠ 0) :
    (broydenClassHessianUpdate B s y θ).mulVec s = y := by
  have hDfp : (dfpDualHessianUpdate B s y).mulVec s = y := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      congrArg WithLp.ofLp
        (dfpDualHessianUpdate_mulVec B s y (by simpa [dotProduct_comm] using hsy))
  have hBfgs : (bfgsHessianUpdate B s y).mulVec s = y := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      congrArg WithLp.ofLp
        (bfgsHessianUpdate_mulVec B s y (by simpa [dotProduct_comm] using hsy) hsBs)
  -- Evaluate the Hessian-form affine combination on `s` and collapse both endpoint secant laws.
  calc
    (broydenClassHessianUpdate B s y θ).mulVec s
        = θ • (dfpDualHessianUpdate B s y).mulVec s
            + (1 - θ) • (bfgsHessianUpdate B s y).mulVec s := by
              simp [broydenClassHessianUpdate, Matrix.add_mulVec, Matrix.smul_mulVec]
    _ = θ • y + (1 - θ) • y := by
          rw [hDfp, hBfgs]
    _ = y := by
          ext i
          simp
          ring
