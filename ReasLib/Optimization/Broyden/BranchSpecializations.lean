/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.CoordinateFamily
public import ReasLib.Optimization.SR1.Coordinates

import Mathlib.Tactic

/-!
# Specializations of the inverse Broyden family

The inverse Broyden family has DFP and BFGS as its parameter-zero and
parameter-one endpoints. The rank-two and outer-product expansions identify
the parameter that gives the symmetric rank-one (SR1) update. The Hoshino
parameter has two sign branches, each of which gives an explicit substitution
into the same Broyden update formula.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section
open Matrix
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- The source SR1 specialization parameter from `(5.2.4)`,
`φ = (sᵀ y) / ((s - H y)ᵀ y)`. -/
def broydenClassSR1Parameter (H : MatrixN) (s y : Point) : ℝ :=
  dotProduct s y / dotProduct (s - H.toEuclideanLin y) y

/-- Expanding `broydenClassSR1Parameter` recovers the source quotient
`(sᵀ y) / ((s - H y)ᵀ y)`. -/
theorem broydenClassSR1Parameter_eq (H : MatrixN) (s y : Point) :
    broydenClassSR1Parameter H s y =
      dotProduct s y / dotProduct (s - H.toEuclideanLin y) y := by
  rfl

/-- Helper for Chapter05 Definition 5.2-extra-1: the Broyden direction outer product expands
into the common `s sᵀ`, mixed, and `(H y) (H y)ᵀ` basis used by the rank-two formulas. -/
theorem broydenClassDirection_outer_eq
    (H : MatrixN) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    Matrix.vecMulVec (broydenClassDirection H s y) (broydenClassDirection H s y) =
      (dotProduct y (H.mulVec y) / (dotProduct s y) ^ (2 : ℕ)) • Matrix.vecMulVec s s
        - (dotProduct s y)⁻¹ •
            (Matrix.vecMulVec (H.mulVec y) s + Matrix.vecMulVec s (H.mulVec y))
        + (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y) := by
  -- Expand the correction direction and normalize its rank-one outer product entrywise.
  ext i j
  simp [broydenClassDirection, Matrix.vecMulVec_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, sub_eq_add_neg, pow_two]
  field_simp [hsy, hyHy.ne']
  simp [pow_two, Real.sq_sqrt (le_of_lt hyHy)]
  ring_nf

/-- Helper for Chapter05 Definition 5.2-extra-1: the SR1 residual outer product expands into
the same outer-product basis as the Broyden correction term. -/
theorem sr1Residual_outer_eq
    (H : MatrixN) (s y : Point) :
    Matrix.vecMulVec (sr1Residual H y s) (sr1Residual H y s) =
      Matrix.vecMulVec s s
        - (Matrix.vecMulVec (H.mulVec y) s + Matrix.vecMulVec s (H.mulVec y))
        + Matrix.vecMulVec (H.mulVec y) (H.mulVec y) := by
  -- Expand the residual `s - H y` and collect the resulting outer-product terms.
  ext i j
  simp [sr1Residual, Matrix.vecMulVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    sub_eq_add_neg]
  ring

/-- The general rank-two ansatz `(5.2.7)` together with the quasi-Newton scalar relations
`1 = a * sᵀ y + b * yᵀ H y`, `0 = 1 + b * sᵀ y + c * yᵀ H y`, and
`b = -φ / (sᵀ y)` yields the Broyden explicit formula `(5.2.4)`. -/
theorem rankTwoUpdate_eq_broydenClassInverseUpdate
    (H : MatrixN) (hH : Matrix.IsSymm H) (s y : Point) (a b c φ : ℝ)
    (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) (hb : b = -φ / dotProduct s y)
    (ha : 1 = a * dotProduct s y + b * dotProduct y (H.mulVec y))
    (hc : 0 = 1 + b * dotProduct s y + c * dotProduct y (H.mulVec y)) :
    H
        + a • Matrix.vecMulVec s s
        + b • (Matrix.vecMulVec (H.mulVec y) s + Matrix.vecMulVec s (H.mulVec y))
        + c • Matrix.vecMulVec (H.mulVec y) (H.mulVec y) =
      broydenClassInverseUpdate H s y φ := by
  have ha' :
      a = (dotProduct s y)⁻¹ + φ * dotProduct y (H.mulVec y) / (dotProduct s y) ^ (2 : ℕ) := by
    -- Solve the `s sᵀ` coefficient from the first scalar quasi-Newton relation.
    rw [hb] at ha
    field_simp [hsy] at ha ⊢
    linarith
  have hc' : c = (φ - 1) / dotProduct y (H.mulVec y) := by
    -- Solve the `(H y) (H y)ᵀ` coefficient from the second scalar relation.
    have hcCoef : c * dotProduct y (H.mulVec y) = φ - 1 := by
      rw [hb] at hc
      field_simp [hsy] at hc
      nlinarith
    exact (eq_div_iff hyHy.ne').2 hcCoef
  -- Route correction: first rewrite the Broyden correction into the common outer-product basis.
  rw [broydenClassInverseUpdate_eq_explicit H hH s y φ hsy hyHy,
    broydenClassDirection_outer_eq H s y hsy hyHy, ha', hb, hc']
  -- Once all rank-one terms share the same basis, the statement is a scalar coefficient check.
  ext i j
  simp [Matrix.vecMulVec_apply, sub_eq_add_neg, pow_two]
  field_simp [hsy, hyHy.ne']
  ring_nf

/-- The Broyden correction vector is orthogonal to `y` when the secant denominators are
well-defined. -/
theorem broydenClassDirection_dotProduct_right
    (H : MatrixN) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    dotProduct (broydenClassDirection H s y) y = 0 := by
  -- Expand the direction formula and cancel the two normalized unit pairings with `y`.
  simp [broydenClassDirection, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_sub,
    dotProduct_smul, dotProduct_comm, hsy, hyHy.ne']

/-- Setting `φ = 0` in the Broyden class recovers the canonical DFP inverse update. -/
theorem broydenClassInverseUpdate_zero (H : MatrixN) (s y : Point) :
    broydenClassInverseUpdate H s y 0 = dfpInverseUpdate H s y := by
  -- Substitute `φ = 0` into the defining convex combination.
  simp [broydenClassInverseUpdate]

/-- Setting `φ = 1` in the Broyden class recovers the canonical BFGS inverse update. -/
theorem broydenClassInverseUpdate_one (H : MatrixN) (s y : Point) :
    broydenClassInverseUpdate H s y 1 = bfgsInverseUpdate H s y := by
  -- Substitute `φ = 1` into the defining convex combination.
  simp [broydenClassInverseUpdate]

/-- Setting `φ = (sᵀ y) / ((s - H y)ᵀ y)` in `(5.2.4)` gives the source SR1
specialization. -/
theorem broydenClassInverseUpdate_eq_sr1Specialization
    (H : MatrixN) (hH : Matrix.IsSymm H) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y))
    (hsr1 : dotProduct (s - H.toEuclideanLin y) y ≠ 0) :
    broydenClassInverseUpdate H s y (broydenClassSR1Parameter H s y) = sr1Update H s y := by
  let p := dotProduct s y
  let q := dotProduct y (H.mulVec y)
  let r := dotProduct (s - H.toEuclideanLin y) y
  have hp : p ≠ 0 := by
    simpa [p] using hsy
  have hr : r ≠ 0 := by
    simpa [r] using hsr1
  have hDenom : r = p - q := by
    simp [p, q, r, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_sub, dotProduct_comm]
  have hParam : broydenClassSR1Parameter H s y = p / r := by
    simp [broydenClassSR1Parameter, p, r]
  have hSr1Expand :
      sr1Update H s y =
        H
          + r⁻¹ • Matrix.vecMulVec s s
          + (-r⁻¹) • (Matrix.vecMulVec (H.mulVec y) s + Matrix.vecMulVec s (H.mulVec y))
          + r⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y) := by
    have hResidualDenom : dotProduct (sr1Residual H y s) y = r := by
      simp [sr1Residual, r]
    rw [sr1Update, hResidualDenom, sr1Residual_outer_eq H s y]
    -- Expand the SR1 residual outer product into the common rank-two basis.
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    ring
  have hb : -r⁻¹ = -(p / r) / p := by
    field_simp [hp, hr]
  have ha : 1 = r⁻¹ * p + (-r⁻¹) * q := by
    rw [hDenom]
    have hr' : p - q ≠ 0 := by
      simpa [hDenom] using hr
    have hmul : (p - q) * (p - q)⁻¹ = 1 := mul_inv_cancel₀ hr'
    nlinarith
  have hc : 0 = 1 + (-r⁻¹) * p + r⁻¹ * q := by
    rw [hDenom]
    have hr' : p - q ≠ 0 := by
      simpa [hDenom] using hr
    have hmul : (p - q) * (p - q)⁻¹ = 1 := mul_inv_cancel₀ hr'
    nlinarith
  have hRankTwo :
      H
          + r⁻¹ • Matrix.vecMulVec s s
          + (-r⁻¹) • (Matrix.vecMulVec (H.mulVec y) s + Matrix.vecMulVec s (H.mulVec y))
          + r⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y) =
        broydenClassInverseUpdate H s y (p / r) :=
    rankTwoUpdate_eq_broydenClassInverseUpdate H hH s y r⁻¹ (-r⁻¹) r⁻¹ (p / r) hsy hyHy hb ha hc
  -- Route correction: identify SR1 with the generic rank-two ansatz and then invoke the Broyden
  -- rank-two characterization at the SR1 parameter.
  calc
    broydenClassInverseUpdate H s y (broydenClassSR1Parameter H s y)
        = broydenClassInverseUpdate H s y (p / r) := by
            rw [hParam]
    _ = H
          + r⁻¹ • Matrix.vecMulVec s s
          + (-r⁻¹) • (Matrix.vecMulVec (H.mulVec y) s + Matrix.vecMulVec s (H.mulVec y))
          + r⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y) := by
            simpa using hRankTwo.symm
    _ = sr1Update H s y := by
          simpa using hSr1Expand.symm

/-- Helper for Chapter05 Definition 5.2-extra-1: the two sign branches in the Hoshino
parameter formula `(5.2.6)`. -/
inductive BroydenClassHoshinoBranch where
  | plus
  | minus

namespace BroydenClassHoshinoBranch

/-- Helper for Chapter05 Definition 5.2-extra-1: the real sign `±1` attached to a Hoshino
branch. -/
def toReal : BroydenClassHoshinoBranch → ℝ
  | plus => 1
  | minus => -1

/-- Helper for Chapter05 Definition 5.2-extra-1: the `plus` branch contributes the sign `1`. -/
@[simp] theorem toReal_plus : BroydenClassHoshinoBranch.plus.toReal = (1 : ℝ) := rfl

/-- Helper for Chapter05 Definition 5.2-extra-1: the `minus` branch contributes the sign `-1`. -/
@[simp] theorem toReal_minus : BroydenClassHoshinoBranch.minus.toReal = (-1 : ℝ) := rfl

end BroydenClassHoshinoBranch

/-- The source Hoshino specialization parameter from `(5.2.6)`,
`φ = 1 / (1 ∓ (yᵀ H y / sᵀ y))`, encoded by the two source branches
`BroydenClassHoshinoBranch.plus` and `BroydenClassHoshinoBranch.minus`. -/
def broydenClassHoshinoParameter
    (H : MatrixN) (s y : Point) (σ : BroydenClassHoshinoBranch) : ℝ :=
  (1 - σ.toReal * (dotProduct y (H.mulVec y) / dotProduct s y))⁻¹

/-- Expanding `broydenClassHoshinoParameter` gives the source formula `(5.2.6)` after fixing
one of the two Hoshino sign branches. -/
theorem broydenClassHoshinoParameter_eq
    (H : MatrixN) (s y : Point) (σ : BroydenClassHoshinoBranch) :
    broydenClassHoshinoParameter H s y σ =
      (1 - σ.toReal * (dotProduct y (H.mulVec y) / dotProduct s y))⁻¹ := by
  rfl

/-- Substituting the Hoshino parameter from `(5.2.6)` gives the corresponding source
Broyden-class member for one of the two textbook sign branches. -/
theorem broydenClassInverseUpdate_eq_hoshinoSpecialization
    (H : MatrixN) (hH : Matrix.IsSymm H) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) (σ : BroydenClassHoshinoBranch) :
    broydenClassInverseUpdate H s y (broydenClassHoshinoParameter H s y σ) =
      H
        + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s
        - (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)
        + broydenClassHoshinoParameter H s y σ • Matrix.vecMulVec
            (broydenClassDirection H s y)
            (broydenClassDirection H s y) := by
  -- This is exactly the explicit Broyden formula with the Hoshino parameter substituted in.
  simpa using
    broydenClassInverseUpdate_eq_explicit H hH s y
      (broydenClassHoshinoParameter H s y σ) hsy hyHy
