/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
public import ReasLib.Optimization.LeastSquares.NormalEquation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivatives of a polynomial least-squares problem

Five polynomial residuals in three variables define a least-squares objective.
The module computes the Jacobian, objective gradient, and Hessian explicitly,
including the residual-weighted correction to the Jacobian Gram matrix. At
the origin, the correction changes the first diagonal entry, so the Gram
matrix and the full Hessian have different Euclidean actions.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

@[expose] public section

open Matrix

noncomputable section

namespace LeastSquares.PolynomialExample

/-- Five polynomial residuals on `ℝ³`: two sphere equations, two affine equations,
and a cubic polynomial with a squared affine term. -/
def residual (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 <|
    ![
      x 0 ^ (2 : ℕ) + x 1 ^ (2 : ℕ) + x 2 ^ (2 : ℕ) - 1,
      x 0 ^ (2 : ℕ) + x 1 ^ (2 : ℕ) + (x 2 - 2) ^ (2 : ℕ) - 1,
      x 0 + x 1 + x 2 - 1,
      x 0 + x 1 - x 2 + 1,
      x 0 ^ (3 : ℕ) + 3 * x 1 ^ (2 : ℕ) + (5 * x 2 - x 0 + 1) ^ (2 : ℕ) - 36
    ]

/-- The nonlinear least-squares objective `f(x) = (1 / 2) * ‖r(x)‖^2` for the five polynomial residuals. -/
def objective (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  nonlinearLeastSquaresObjective residual x

/-- The explicit five-by-three Jacobian matrix `J(x)` of the polynomial residual map. -/
def jacobianMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 5) (Fin 3) ℝ :=
  !![
    (2 * x 0 : ℝ), 2 * x 1, 2 * x 2;
    (2 * x 0 : ℝ), 2 * x 1, 2 * (x 2 - 2);
    (1 : ℝ), 1, 1;
    (1 : ℝ), 1, -1;
    3 * x 0 ^ (2 : ℕ) - 2 * (5 * x 2 - x 0 + 1), 6 * x 1, 10 * (5 * x 2 - x 0 + 1)
  ]

/-- The expanded vector `J(x)ᵀ r(x)` for the gradient of the half-squared residual objective. -/
def gradientVector (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r := residual x
  WithLp.toLp 2 <|
    ![
      2 * x 0 * r 0 + 2 * x 0 * r 1 + r 2 + r 3 +
        (3 * x 0 ^ (2 : ℕ) - 2 * (5 * x 2 - x 0 + 1)) * r 4,
      2 * x 1 * r 0 + 2 * x 1 * r 1 + r 2 + r 3 + (6 * x 1) * r 4,
      2 * x 2 * r 0 + 2 * (x 2 - 2) * r 1 + r 2 - r 3 + 10 * (5 * x 2 - x 0 + 1) * r 4
    ]

/-- The expanded Gauss–Newton normal matrix `J(x)ᵀ J(x)` of the polynomial residual map. -/
def normalMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := x 0
  let b := x 1
  let c := x 2
  let g₁ := 3 * a ^ (2 : ℕ) - 2 * (5 * c - a + 1)
  let g₃ := 10 * (5 * c - a + 1)
  !![
    (2 * a) ^ (2 : ℕ) + (2 * a) ^ (2 : ℕ) + 1 + 1 + g₁ ^ (2 : ℕ),
    (2 * a) * (2 * b) + (2 * a) * (2 * b) + 1 + 1 + g₁ * (6 * b),
    (2 * a) * (2 * c) + (2 * a) * (2 * (c - 2)) + 1 - 1 + g₁ * g₃;
    (2 * a) * (2 * b) + (2 * a) * (2 * b) + 1 + 1 + g₁ * (6 * b),
    (2 * b) ^ (2 : ℕ) + (2 * b) ^ (2 : ℕ) + 1 + 1 + (6 * b) ^ (2 : ℕ),
    (2 * b) * (2 * c) + (2 * b) * (2 * (c - 2)) + 1 - 1 + (6 * b) * g₃;
    (2 * a) * (2 * c) + (2 * a) * (2 * (c - 2)) + 1 - 1 + g₁ * g₃,
    (2 * b) * (2 * c) + (2 * b) * (2 * (c - 2)) + 1 - 1 + (6 * b) * g₃,
    (2 * c) ^ (2 : ℕ) + (2 * (c - 2)) ^ (2 : ℕ) + 1 + 1 + g₃ ^ (2 : ℕ)
  ]

/-- The residual-weighted second-derivative correction `∑ rᵢ(x) ∇² rᵢ(x)` for the
nonlinear least-squares Hessian. The two affine residuals have zero Hessian. -/
def correctionMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := residual x
  r 0 • !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2] +
    r 1 • !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2] +
      r 4 • !![(6 * x 0 + 2 : ℝ), 0, -10; 0, 6, 0; -10, 0, 50]

/-- The explicit Hessian matrix `∇² f(x)` given by the normal matrix plus the
residual-weighted second-derivative correction. -/
def hessianMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  normalMatrix x + correctionMatrix x

/-- The origin in the three-dimensional domain of the polynomial residual map. -/
def zeroPoint : EuclideanSpace ℝ (Fin 3) :=
  0

/-- The Fréchet derivative of the squared `i`-th coordinate at `x` is
the coordinate projection scaled by `2 * x i`. -/
private theorem coordSq_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ (2 : ℕ))
      (((2 : ℝ) * x i) • (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have hCoord :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    PiLp.hasFDerivAt_apply (p := 2) x i
  simpa using hCoord.pow 2

/-- The Fréchet derivative of the cubed `i`-th coordinate at `x` is
the coordinate projection scaled by `3 * (x i)^2`. -/
private theorem coordCube_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ (3 : ℕ))
      ((3 * x i ^ (2 : ℕ) : ℝ) •
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have hCoord :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    PiLp.hasFDerivAt_apply (p := 2) x i
  simpa using hCoord.pow 3

/-- The affine residual
`y ↦ y.ofLp 0 + y.ofLp 1 + y.ofLp 2 - 1` has constant gradient `![1, 1, 1]`. -/
private theorem affinePlus_gradient_eq :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 + y 2 - 1) =
      fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![(1 : ℝ), 1, 1] := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hRaw :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 + y 2 - 1)
        (((coord0 + coord1) + coord2)) x := by
    simpa [coord0, coord1, coord2, add_assoc] using
      (((PiLp.hasFDerivAt_apply (p := 2) x 0).add (PiLp.hasFDerivAt_apply (p := 2) x 1)).add
        (PiLp.hasFDerivAt_apply (p := 2) x 2)).sub_const (1 : ℝ)
  refine hRaw.congr_fderiv ?_
  ext v
  simp [coord0, coord1, coord2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]

/-- The affine residual
`y ↦ y.ofLp 0 + y.ofLp 1 - y.ofLp 2 + 1` has constant gradient `![1, 1, -1]`. -/
private theorem affineMinus_gradient_eq :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 - y 2 + 1) =
      fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![(1 : ℝ), 1, -1] := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hBaseRaw :
      HasFDerivAt
        (((fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) + fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) - fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
        ((coord0 + coord1) - coord2) x := by
    exact ((PiLp.hasFDerivAt_apply (p := 2) x 0).add (PiLp.hasFDerivAt_apply (p := 2) x 1)).sub
      (PiLp.hasFDerivAt_apply (p := 2) x 2)
  have hBase :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1) - y 2)
        ((coord0 + coord1) - coord2) x := by
    refine hBaseRaw.congr_of_eventuallyEq ?_
    exact Filter.EventuallyEq.of_eq (by
      funext y
      rfl)
  have hRaw :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 - y 2 + 1)
        ((coord0 + coord1) - coord2) x := by
    refine (hBase.add_const (1 : ℝ)).congr_of_eventuallyEq ?_
    exact Filter.EventuallyEq.of_eq (by
      funext y
      ring)
  refine hRaw.congr_fderiv ?_
  ext v
  simp [coord0, coord1, coord2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The spherical residual
`y ↦ y 0^2 + y 1^2 + y 2^2 - 1` has gradient `![2 y 0, 2 y 1, 2 y 2]`. -/
private theorem sphere_gradient_eq :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + y 2 ^ (2 : ℕ) - 1) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![(2 : ℝ) * y 0, 2 * y 1, 2 * y 2] := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hRaw :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + y 2 ^ (2 : ℕ) - 1)
        ((((2 * x 0 : ℝ) • coord0) + (2 * x 1 : ℝ) • coord1) + (2 * x 2 : ℝ) • coord2) x := by
    -- Differentiate the three quadratic coordinates before comparing with the Euclidean gradient.
    simpa [coord0, coord1, coord2, add_assoc] using
      (((coordSq_hasFDerivAt x 0).add (coordSq_hasFDerivAt x 1)).add
        (coordSq_hasFDerivAt x 2)).sub_const (1 : ℝ)
  refine hRaw.congr_fderiv ?_
  ext v
  simp [coord0, coord1, coord2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring_nf

/-- The shifted spherical residual
`y ↦ y 0^2 + y 1^2 + (y 2 - 2)^2 - 1` has gradient `![2 y 0, 2 y 1, 2 (y 2 - 2)]`. -/
private theorem shiftedSphere_gradient_eq :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + (y 2 - 2) ^ (2 : ℕ) - 1) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![(2 : ℝ) * y 0, 2 * y 1, 2 * (y 2 - 2)] := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hRaw :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + (y 2 - 2) ^ (2 : ℕ) - 1)
        ((((2 * x 0 : ℝ) • coord0) + (2 * x 1 : ℝ) • coord1) +
          (2 * (x 2 - 2) : ℝ) • coord2) x := by
    have hShift :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 - 2) coord2 x := by
      -- The shifted third coordinate has the same derivative as the raw coordinate.
      simpa [coord2, sub_eq_add_neg] using (PiLp.hasFDerivAt_apply (p := 2) x 2).sub_const (2 : ℝ)
    have hShiftSq :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 - 2) ^ (2 : ℕ))
          ((2 * (x 2 - 2) : ℝ) • coord2) x := by
      simpa using hShift.pow 2
    simpa [coord0, coord1, coord2, add_assoc] using
      (((coordSq_hasFDerivAt x 0).add (coordSq_hasFDerivAt x 1)).add
        hShiftSq).sub_const (1 : ℝ)
  refine hRaw.congr_fderiv ?_
  ext v
  simp [coord0, coord1, coord2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring_nf

/-- The polynomial residual
`y ↦ y 0^3 + 3 y 1^2 + (5 y 2 - y 0 + 1)^2 - 36` has the displayed gradient field. -/
private theorem cubicResidual_gradient_eq :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦
      y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 <|
          ![
            3 * y 0 ^ (2 : ℕ) + 2 * y 0 - 10 * y 2 - 2,
            6 * y 1,
            50 * y 2 - 10 * y 0 + 10
          ] := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hRaw :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36)
        ((((3 * x 0 ^ (2 : ℕ) - 2 * (5 * x 2 - x 0 + 1) : ℝ) • coord0) +
            (6 * x 1 : ℝ) • coord1) +
          (10 * (5 * x 2 - x 0 + 1) : ℝ) • coord2) x := by
    have hLinear :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ 5 * y 2 - y 0 + 1)
          (((5 : ℝ) • coord2) - coord0) x := by
      have hBase :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 5 * y 2 - y 0)
            (((5 : ℝ) • coord2) - coord0) x := by
        exact ((PiLp.hasFDerivAt_apply (p := 2) x 2).const_mul (5 : ℝ)).sub
          (PiLp.hasFDerivAt_apply (p := 2) x 0)
      refine (hBase.add_const (1 : ℝ)).congr_of_eventuallyEq ?_
      exact Filter.EventuallyEq.of_eq (by
        funext y
        ring)
    have hLinearSq :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ (5 * y 2 - y 0 + 1) ^ (2 : ℕ))
          ((-(2 * (5 * x 2 - x 0 + 1) : ℝ)) • coord0 +
            (10 * (5 * x 2 - x 0 + 1) : ℝ) • coord2) x := by
      have hRawSq :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ (5 * y 2 - y 0 + 1) ^ (2 : ℕ))
            (((2 * (5 * x 2 - x 0) + 2 : ℝ)) • (((5 : ℝ) • coord2) - coord0)) x := by
        simpa [two_mul, mul_add, add_assoc, add_left_comm, add_comm] using hLinear.pow 2
      refine hRawSq.congr_fderiv ?_
      ext v
      simp [coord0, coord2, sub_eq_add_neg]
      ring
    have hY1 :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 1 ^ (2 : ℕ))
          ((6 * x 1 : ℝ) • coord1) x := by
      have hRawY1 :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 1 ^ (2 : ℕ))
            ((3 : ℝ) • ((2 * x 1 : ℝ) • coord1)) x := by
        simpa using (coordSq_hasFDerivAt x 1).const_mul (3 : ℝ)
      refine hRawY1.congr_fderiv ?_
      ext v
      simp [coord1]
      ring
    have hBase :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36)
          (((3 * x 0 ^ (2 : ℕ) : ℝ) • coord0 + (6 * x 1 : ℝ) • coord1) +
            ((-(2 * (5 * x 2 - x 0 + 1) : ℝ)) • coord0 +
              (10 * (5 * x 2 - x 0 + 1) : ℝ) • coord2)) x := by
      -- Combine the cubic, quadratic, and shifted-square pieces before simplifying the final row.
      simpa [add_assoc] using
        (((coordCube_hasFDerivAt x 0).add hY1).add hLinearSq).sub_const (36 : ℝ)
    refine hBase.congr_fderiv ?_
    ext v
    simp [coord0, coord1, coord2, sub_eq_add_neg]
    ring
  refine hRaw.congr_fderiv ?_
  ext v
  simp [coord0, coord1, coord2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The spherical gradient field has constant derivative
equal to the `2 I` matrix. -/
private theorem sphereGradient_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![(2 : ℝ) * y 0, 2 * y 1, 2 * y 2])
      ((Matrix.toEuclideanLin !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]).toContinuousLinearMap) x := by
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  -- Differentiate the displayed vector field coordinatewise.
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  ·
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 0) ((2 : ℝ) • coord0) x := by
      simpa [coord0] using (PiLp.hasFDerivAt_apply (p := 2) x 0).const_mul (2 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ·
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 1) ((2 : ℝ) • coord1) x := by
      simpa [coord1] using (PiLp.hasFDerivAt_apply (p := 2) x 1).const_mul (2 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ·
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 2) ((2 : ℝ) • coord2) x := by
      simpa [coord2] using (PiLp.hasFDerivAt_apply (p := 2) x 2).const_mul (2 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The shifted spherical gradient field still has constant
derivative `2 I`. -/
private theorem shiftedSphereGradient_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![(2 : ℝ) * y 0, 2 * y 1, 2 * (y 2 - 2)])
      ((Matrix.toEuclideanLin !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]).toContinuousLinearMap) x := by
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  -- Differentiate the shifted-coordinate vector field coordinatewise.
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  ·
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 0) ((2 : ℝ) • coord0) x := by
      simpa [coord0] using (PiLp.hasFDerivAt_apply (p := 2) x 0).const_mul (2 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ·
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 1) ((2 : ℝ) • coord1) x := by
      simpa [coord1] using (PiLp.hasFDerivAt_apply (p := 2) x 1).const_mul (2 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ·
    have hShift :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 - 2) coord2 x := by
      simpa [coord2, sub_eq_add_neg] using (PiLp.hasFDerivAt_apply (p := 2) x 2).sub_const (2 : ℝ)
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * (y 2 - 2)) ((2 : ℝ) • coord2) x := by
      simpa [two_mul] using hShift.const_mul (2 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- Differentiating the polynomial residual gradient gives the
displayed residual Hessian matrix. -/
private theorem cubicResidualGradient_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 <|
          ![
            3 * y 0 ^ (2 : ℕ) + 2 * y 0 - 10 * y 2 - 2,
            6 * y 1,
            50 * y 2 - 10 * y 0 + 10
          ])
      ((Matrix.toEuclideanLin
        !![(6 * x 0 + 2 : ℝ), 0, -10; 0, 6, 0; -10, 0, 50]).toContinuousLinearMap) x := by
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 0 ^ (2 : ℕ) + 2 * y 0 - 10 * y 2 - 2)
          (((6 * x 0 + 2 : ℝ) • coord0) - (10 : ℝ) • coord2) x := by
      have hSquare :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 0 ^ (2 : ℕ))
            ((6 * x 0 : ℝ) • coord0) x := by
        have hRawSq :
            HasFDerivAt
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 0 ^ (2 : ℕ))
              ((3 : ℝ) • ((2 * x 0 : ℝ) • coord0)) x := by
          simpa using (coordSq_hasFDerivAt x 0).const_mul (3 : ℝ)
        refine hRawSq.congr_fderiv ?_
        ext v
        simp [coord0]
        ring
      have hCoord0 :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 0) ((2 : ℝ) • coord0) x := by
        simpa [two_mul, coord0] using (PiLp.hasFDerivAt_apply (p := 2) x 0).const_mul (2 : ℝ)
      have hCoord2 :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (10 : ℝ) * y 2) ((10 : ℝ) • coord2) x := by
        simpa [coord2] using (PiLp.hasFDerivAt_apply (p := 2) x 2).const_mul (10 : ℝ)
      have hBaseRaw :
            HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 0 ^ (2 : ℕ) + (2 : ℝ) * y 0 - (10 : ℝ) * y 2 - 2)
            ((2 : ℝ) • coord0 + ((6 * x 0 : ℝ) • coord0 + -(10 : ℝ) • coord2)) x := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          ((hSquare.add hCoord0).sub hCoord2).sub_const (2 : ℝ)
      refine hBaseRaw.congr_fderiv ?_
      ext v
      simp [coord0, coord2, sub_eq_add_neg]
      ring
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three, sub_eq_add_neg]
  ·
    have hRaw :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (6 : ℝ) * y 1) ((6 : ℝ) • coord1) x := by
      simpa [coord1] using (PiLp.hasFDerivAt_apply (p := 2) x 1).const_mul (6 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ 50 * y 2 - 10 * y 0 + 10)
          (((50 : ℝ) • coord2) - (10 : ℝ) • coord0) x := by
      have hCoord2 :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (50 : ℝ) * y 2) ((50 : ℝ) • coord2) x := by
        simpa [coord2] using (PiLp.hasFDerivAt_apply (p := 2) x 2).const_mul (50 : ℝ)
      have hCoord0 :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (10 : ℝ) * y 0) ((10 : ℝ) • coord0) x := by
        simpa [coord0] using (PiLp.hasFDerivAt_apply (p := 2) x 0).const_mul (10 : ℝ)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (hCoord2.sub hCoord0).add_const (10 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three, sub_eq_add_neg]
    ring

/-- The residual map has derivative given by the displayed
Jacobian matrix. -/
private theorem residual_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt residual
      ((Matrix.toEuclideanLin (jacobianMatrix x)).toContinuousLinearMap) x := by
  -- The displayed Jacobian is exactly the derivative obtained by differentiating each residual
  -- coordinate and then repackaging the result on Euclidean space.
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
  let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1
  let coord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + y 2 ^ (2 : ℕ) - 1)
          ((((2 * x 0 : ℝ) • coord0) + (2 * x 1 : ℝ) • coord1) + (2 * x 2 : ℝ) • coord2) x := by
      simpa [coord0, coord1, coord2, add_assoc] using
        (((coordSq_hasFDerivAt x 0).add (coordSq_hasFDerivAt x 1)).add
          (coordSq_hasFDerivAt x 2)).sub_const (1 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord1, coord2, jacobianMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, add_assoc]
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + (y 2 - 2) ^ (2 : ℕ) - 1)
          ((((2 * x 0 : ℝ) • coord0) + (2 * x 1 : ℝ) • coord1) +
            (2 * (x 2 - 2) : ℝ) • coord2) x := by
      have hShift :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 - 2) coord2 x := by
        simpa [coord2, sub_eq_add_neg] using (PiLp.hasFDerivAt_apply (p := 2) x 2).sub_const (2 : ℝ)
      have hShiftSq :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 - 2) ^ (2 : ℕ))
            ((2 * (x 2 - 2) : ℝ) • coord2) x := by
        simpa using hShift.pow 2
      simpa [coord0, coord1, coord2, add_assoc] using
        (((coordSq_hasFDerivAt x 0).add (coordSq_hasFDerivAt x 1)).add
          hShiftSq).sub_const (1 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord1, coord2, jacobianMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, add_assoc]
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 + y 2 - 1)
          (((coord0 + coord1) + coord2)) x := by
      simpa [coord0, coord1, coord2, add_assoc] using
        (((PiLp.hasFDerivAt_apply (p := 2) x 0).add (PiLp.hasFDerivAt_apply (p := 2) x 1)).add
          (PiLp.hasFDerivAt_apply (p := 2) x 2)).sub_const (1 : ℝ)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord1, coord2, jacobianMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, add_assoc]
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 - y 2 + 1)
          ((coord0 + coord1) - coord2) x := by
      have hBaseRaw :
          HasFDerivAt
            (((fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) + fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) - fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
            ((coord0 + coord1) - coord2) x := by
        exact ((PiLp.hasFDerivAt_apply (p := 2) x 0).add (PiLp.hasFDerivAt_apply (p := 2) x 1)).sub
          (PiLp.hasFDerivAt_apply (p := 2) x 2)
      have hBase :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1) - y 2)
            ((coord0 + coord1) - coord2) x := by
        refine hBaseRaw.congr_of_eventuallyEq ?_
        exact Filter.EventuallyEq.of_eq (by
          funext y
          rfl)
      refine (hBase.add_const (1 : ℝ)).congr_of_eventuallyEq ?_
      exact Filter.EventuallyEq.of_eq (by
        funext y
        ring)
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord1, coord2, jacobianMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, add_assoc]
    ring
  ·
    have hRaw :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36)
          ((((3 * x 0 ^ (2 : ℕ) - 2 * (5 * x 2 - x 0 + 1) : ℝ) • coord0) +
              (6 * x 1 : ℝ) • coord1) +
            (10 * (5 * x 2 - x 0 + 1) : ℝ) • coord2) x := by
      have hLinear :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 5 * y 2 - y 0 + 1)
            (((5 : ℝ) • coord2) - coord0) x := by
        have hBase :
            HasFDerivAt
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ 5 * y 2 - y 0)
              (((5 : ℝ) • coord2) - coord0) x := by
          exact ((PiLp.hasFDerivAt_apply (p := 2) x 2).const_mul (5 : ℝ)).sub
            (PiLp.hasFDerivAt_apply (p := 2) x 0)
        refine (hBase.add_const (1 : ℝ)).congr_of_eventuallyEq ?_
        exact Filter.EventuallyEq.of_eq (by
          funext y
          ring)
      have hLinearSq :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ (5 * y 2 - y 0 + 1) ^ (2 : ℕ))
            ((-(2 * (5 * x 2 - x 0 + 1) : ℝ)) • coord0 +
              (10 * (5 * x 2 - x 0 + 1) : ℝ) • coord2) x := by
        have hRawSq :
            HasFDerivAt
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ (5 * y 2 - y 0 + 1) ^ (2 : ℕ))
              (((2 * (5 * x 2 - x 0) + 2 : ℝ)) • (((5 : ℝ) • coord2) - coord0)) x := by
          simpa [two_mul, mul_add, add_assoc, add_left_comm, add_comm] using hLinear.pow 2
        refine hRawSq.congr_fderiv ?_
        ext v
        simp [coord0, coord2, sub_eq_add_neg]
        ring
      have hY1 :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 1 ^ (2 : ℕ))
            ((6 * x 1 : ℝ) • coord1) x := by
        have hRawY1 :
            HasFDerivAt
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 1 ^ (2 : ℕ))
              ((3 : ℝ) • ((2 * x 1 : ℝ) • coord1)) x := by
          simpa using (coordSq_hasFDerivAt x 1).const_mul (3 : ℝ)
        refine hRawY1.congr_fderiv ?_
        ext v
        simp [coord1]
        ring
      have hBase :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36)
            (((3 * x 0 ^ (2 : ℕ) : ℝ) • coord0 + (6 * x 1 : ℝ) • coord1) +
              ((-(2 * (5 * x 2 - x 0 + 1) : ℝ)) • coord0 +
                (10 * (5 * x 2 - x 0 + 1) : ℝ) • coord2)) x := by
        simpa [add_assoc] using
          (((coordCube_hasFDerivAt x 0).add hY1).add hLinearSq).sub_const (36 : ℝ)
      refine hBase.congr_fderiv ?_
      ext v
      simp [coord0, coord1, coord2, sub_eq_add_neg]
      ring
    refine (hRaw.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [coord0, coord1, coord2, jacobianMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, add_assoc]

/-- The residual-coordinate Hessian is the Hessian matrix of the corresponding scalar
residual function. -/
private theorem residualCoordinateHessian_eq_hessian
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 5) :
    residualCoordinateHessianMatrix residual i x =
      ConvexAnalysis.hessian
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.equiv (Fin 5) ℝ (residual y) i) x :=
  rfl

/-- Each scalar residual coordinate has the displayed
Hessian matrix. -/
private theorem residualCoordinateHessianMatrix_eq
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 5) :
    residualCoordinateHessianMatrix residual i x =
      match i with
      | 0 => !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]
      | 1 => !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]
      | 2 => (0 : Matrix (Fin 3) (Fin 3) ℝ)
      | 3 => (0 : Matrix (Fin 3) (Fin 3) ℝ)
      | 4 => !![(6 * x 0 + 2 : ℝ), 0, -10; 0, 6, 0; -10, 0, 50] := by
  fin_cases i
  ·
    calc
      residualCoordinateHessianMatrix residual 0 x
          = ConvexAnalysis.hessian
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + y 2 ^ (2 : ℕ) - 1) x := by
                simpa [residual] using
                  residualCoordinateHessian_eq_hessian (x := x) (i := (0 : Fin 5))
      _ = !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2] := by
            have hGrad :
                HasFDerivAt
                  (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + y 2 ^ (2 : ℕ) - 1))
                  ((Matrix.toEuclideanLin !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]).toContinuousLinearMap) x := by
              rw [sphere_gradient_eq]
              simpa using sphereGradient_hasFDerivAt x
            refine ConvexAnalysis.hessian_eq_of_hasFDerivAt_gradient _ x _ ?_
            convert hGrad using 1
            exact ContinuousLinearMap.coe_injective
              (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)
  ·
    -- The shifted sphere has the same constant second-derivative matrix as the first sphere.
    calc
      residualCoordinateHessianMatrix residual 1 x
          = ConvexAnalysis.hessian
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + (y 2 - 2) ^ (2 : ℕ) - 1) x := by
                simpa [residual] using
                  residualCoordinateHessian_eq_hessian (x := x) (i := (1 : Fin 5))
      _ = !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2] := by
            have hGrad :
                HasFDerivAt
                  (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦
                    y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + (y 2 - 2) ^ (2 : ℕ) - 1))
                  ((Matrix.toEuclideanLin !![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]).toContinuousLinearMap) x := by
              rw [shiftedSphere_gradient_eq]
              simpa using shiftedSphereGradient_hasFDerivAt x
            refine ConvexAnalysis.hessian_eq_of_hasFDerivAt_gradient _ x _ ?_
            convert hGrad using 1
            exact ContinuousLinearMap.coe_injective
              (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)
  ·
    -- The affine residual `y 0 + y 1 + y 2 - 1` has constant gradient, so its Hessian vanishes.
    calc
      residualCoordinateHessianMatrix residual 2 x
          = ConvexAnalysis.hessian (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 + y 2 - 1) x := by
                simpa [residual] using
                  residualCoordinateHessian_eq_hessian (x := x) (i := (2 : Fin 5))
      _ = (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
            have hGrad :
                HasFDerivAt
                  (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 + y 2 - 1))
                  ((Matrix.toEuclideanLin (0 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap) x := by
              rw [affinePlus_gradient_eq]
              simpa using
                (hasFDerivAt_const
                  (c := WithLp.toLp 2 ![(1 : ℝ), 1, 1])
                  (x := x))
            refine ConvexAnalysis.hessian_eq_of_hasFDerivAt_gradient _ x _ ?_
            convert hGrad using 1
            exact ContinuousLinearMap.coe_injective
              (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)
  ·
    -- The affine residual `y 0 + y 1 - y 2 + 1` also has zero Hessian.
    calc
      residualCoordinateHessianMatrix residual 3 x
          = ConvexAnalysis.hessian (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 - y 2 + 1) x := by
                simpa [residual] using
                  residualCoordinateHessian_eq_hessian (x := x) (i := (3 : Fin 5))
      _ = (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
            have hGrad :
                HasFDerivAt
                  (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 - y 2 + 1))
                  ((Matrix.toEuclideanLin (0 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap) x := by
              rw [affineMinus_gradient_eq]
              simpa using
                (hasFDerivAt_const
                  (c := WithLp.toLp 2 ![(1 : ℝ), 1, -1])
                  (x := x))
            refine ConvexAnalysis.hessian_eq_of_hasFDerivAt_gradient _ x _ ?_
            convert hGrad using 1
            exact ContinuousLinearMap.coe_injective
              (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)
  ·
    -- The final residual contributes the only nonconstant residual Hessian.
    calc
      residualCoordinateHessianMatrix residual 4 x
          = ConvexAnalysis.hessian
              (fun y : EuclideanSpace ℝ (Fin 3) ↦
                y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36) x := by
                simpa [residual] using
                  residualCoordinateHessian_eq_hessian (x := x) (i := (4 : Fin 5))
      _ = !![(6 * x 0 + 2 : ℝ), 0, -10; 0, 6, 0; -10, 0, 50] := by
            have hGrad :
                HasFDerivAt
                  (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦
                    y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36))
                  ((Matrix.toEuclideanLin
                    !![(6 * x 0 + 2 : ℝ), 0, -10; 0, 6, 0; -10, 0, 50]).toContinuousLinearMap) x := by
              rw [cubicResidual_gradient_eq]
              simpa using cubicResidualGradient_hasFDerivAt x
            refine ConvexAnalysis.hessian_eq_of_hasFDerivAt_gradient _ x _ ?_
            convert hGrad using 1
            exact ContinuousLinearMap.coe_injective
              (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)

/-- The polynomial example objective is the half-squared norm of its residual map. -/
theorem objective_eq :
    objective = nonlinearLeastSquaresObjective residual :=
  rfl

/-- The gradient of the half-squared polynomial residual objective is `J(x)ᵀ r(x)`. -/
private theorem gradient_objective_eq_leastSquaresGradient
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradient objective x = leastSquaresGradient residual x := by
  have hResidualDiff : DifferentiableAt ℝ residual x :=
    (residual_hasFDerivAt x).differentiableAt
  simpa [objective_eq, leastSquaresGradient] using
    gradient_nonlinearLeastSquaresObjective residual x hResidualDiff

/-- The explicit Jacobian matrix is the canonical residual Jacobian specialized to
`residual`. -/
theorem jacobianMatrix_eq (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix x = residualJacobianMatrix residual x := by
  -- Compare the two Jacobian matrices through their actions on arbitrary tangent vectors.
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hcalc :
      Matrix.toEuclideanLin (jacobianMatrix x) v =
        Matrix.toEuclideanLin (residualJacobianMatrix residual x) v := by
    calc
      Matrix.toEuclideanLin (jacobianMatrix x) v
          = ((Matrix.toEuclideanLin (jacobianMatrix x)).toContinuousLinearMap) v := by
              rfl
      _ = fderiv ℝ residual x v := by
            rw [(residual_hasFDerivAt x).fderiv]
      _ = Matrix.toEuclideanLin (residualJacobianMatrix residual x) v := by
            symm
            exact residualJacobianMatrix_apply_eq_fderiv residual x v
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) hcalc

/-- The expanded gradient vector agrees with the least-squares gradient of the polynomial
residual map. -/
theorem gradientVector_eq (x : EuclideanSpace ℝ (Fin 3)) :
    gradientVector x = leastSquaresGradient residual x := by
  -- Compare the explicit coordinate formula with the matrix product `J(x)ᵀ r(x)`.
  calc
    gradientVector x
        = Matrix.toEuclideanLin
            ((jacobianMatrix x).transpose)
            (residual x) := by
              ext i
              fin_cases i
              ·
                simp [gradientVector, jacobianMatrix, Matrix.toEuclideanLin,
                  Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
              ·
                simp [gradientVector, jacobianMatrix, Matrix.toEuclideanLin,
                  Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
              ·
                simp [gradientVector, jacobianMatrix, Matrix.toEuclideanLin,
                  Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
                ring
    _ = leastSquaresGradient residual x := by
          rw [leastSquaresGradient, ← jacobianMatrix_eq]

/-- The expanded matrix `J(x)ᵀ J(x)` agrees with the Gauss–Newton normal matrix of the
polynomial residual map. -/
theorem normalMatrix_eq (x : EuclideanSpace ℝ (Fin 3)) :
    normalMatrix x = gaussNewtonNormalMatrix residual x := by
  -- Expand both sides entrywise and normalize the resulting finite sums.
  rw [gaussNewtonNormalMatrix_eq, ← jacobianMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalMatrix, jacobianMatrix, Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

/-- The three potentially nonzero coordinate Hessian terms sum to the residual-weighted
second-derivative correction matrix. -/
theorem correctionMatrix_eq (x : EuclideanSpace ℝ (Fin 3)) :
    correctionMatrix x =
      leastSquaresCorrectionMatrix residual x := by
  -- Only residual coordinates `0`, `1`, and `4` contribute nontrivial Hessian terms.
  rw [leastSquaresCorrectionMatrix]
  simp [correctionMatrix, residual,
    residualCoordinateHessianMatrix_eq, Fin.sum_univ_five]

/-- The explicit Hessian agrees with the least-squares Hessian matrix of the polynomial
residual map. -/
theorem hessianMatrix_eq (x : EuclideanSpace ℝ (Fin 3)) :
    hessianMatrix x = leastSquaresHessianMatrix residual x := by
  -- Reassemble the Hessian from its Gauss-Newton and correction pieces.
  calc
    hessianMatrix x
        = normalMatrix x + correctionMatrix x := by
            rfl
    _ = gaussNewtonNormalMatrix residual x +
          leastSquaresCorrectionMatrix residual x := by
            rw [normalMatrix_eq,
              correctionMatrix_eq]
    _ = leastSquaresHessianMatrix residual x := by
          rw [leastSquaresHessianMatrix, gaussNewtonNormalMatrix_eq]

/-- At every point, the gradient of the polynomial least-squares objective is the
expanded vector for `J(x)ᵀ r(x)`. -/
theorem gradient_objective (x : EuclideanSpace ℝ (Fin 3)) :
    gradient objective x = gradientVector x := by
  rw [gradient_objective_eq_leastSquaresGradient]
  exact (gradientVector_eq x).symm

/-- The explicit gradient vector is the standard nonlinear least-squares quantity
`Matrix.toEuclideanLin (J(x)ᵀ) (r(x))`. -/
theorem gradientVector_eq_transpose_apply (x : EuclideanSpace ℝ (Fin 3)) :
    gradientVector x =
      Matrix.toEuclideanLin
        ((jacobianMatrix x).transpose)
        (residual x) := by
  -- This is the explicit coordinate spelling of `J(x)ᵀ r(x)`.
  rw [gradientVector_eq, leastSquaresGradient]
  simp [jacobianMatrix_eq]

/-- The Gram product `J(x)ᵀ J(x)` of the explicit Jacobian equals the expanded normal matrix. -/
theorem jacobian_transpose_mul (x : EuclideanSpace ℝ (Fin 3)) :
    (jacobianMatrix x).transpose * jacobianMatrix x =
      normalMatrix x := by
  -- Reinterpret the explicit Gram matrix through the canonical Gauss-Newton owner.
  calc
    (jacobianMatrix x).transpose * jacobianMatrix x
        = (residualJacobianMatrix residual x).transpose *
            residualJacobianMatrix residual x := by
              rw [jacobianMatrix_eq]
    _ = gaussNewtonNormalMatrix residual x := by
          rfl
    _ = normalMatrix x := by
          rw [← normalMatrix_eq]

/-- The derivative of the objective gradient is the Euclidean action of the explicit
Hessian matrix, the sum of the Gauss–Newton matrix and the residual-weighted correction. -/
theorem fderiv_gradient_objective (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (gradient objective) x =
      Matrix.toEuclideanLin (hessianMatrix x) := by
  have hResidualC2 : ContDiffAt ℝ 2 residual x := by
    -- Every residual coordinate is polynomial, so the residual map is `C²` at every point.
    rw [contDiffAt_piLp (p := 2)]
    intro i
    fin_cases i
    ·
      simpa [residual] using
        (show ContDiffAt ℝ 2
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + y 2 ^ (2 : ℕ) - 1) x from by
            fun_prop)
    ·
      simpa [residual] using
        (show ContDiffAt ℝ 2
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ (2 : ℕ) + y 1 ^ (2 : ℕ) + (y 2 - 2) ^ (2 : ℕ) - 1) x from by
            fun_prop)
    ·
      simpa [residual] using
        (show ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 + y 2 - 1) x from by
          fun_prop)
    ·
      simpa [residual] using
        (show ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + y 1 - y 2 + 1) x from by
          fun_prop)
    ·
      simpa [residual] using
        (show ContDiffAt ℝ 2
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            y 0 ^ (3 : ℕ) + 3 * y 1 ^ (2 : ℕ) + (5 * y 2 - y 0 + 1) ^ (2 : ℕ) - 36) x from by
              fun_prop)
  calc
    fderiv ℝ (gradient objective) x
        = Matrix.toEuclideanLin (ConvexAnalysis.hessian objective x) := by
            rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
              ConvexAnalysis.toEuclideanCLM_hessian]
    _ = Matrix.toEuclideanLin (leastSquaresHessianMatrix residual x) := by
          rw [objective_eq]
          exact congrArg Matrix.toEuclideanLin
            (hessian_nonlinearLeastSquaresObjective residual x hResidualC2)
    _ = Matrix.toEuclideanLin (hessianMatrix x) := by
          rw [← hessianMatrix_eq]

/-- At the ambient zero point, the explicit normal and Hessian
matrices already differ in their `(0, 0)` entries. -/
private theorem normalMatrix_ne_hessianMatrix_atZero :
    normalMatrix zeroPoint ≠ hessianMatrix zeroPoint := by
  intro hEq
  -- Compare the first diagonal entries of the two explicit matrices.
  have h00 :
      (normalMatrix zeroPoint) 0 0 =
        (hessianMatrix zeroPoint) 0 0 := by
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hEq
  have h00' := h00
  norm_num [normalMatrix, hessianMatrix, correctionMatrix,
    residual, zeroPoint] at h00'
  have h00'' : 4 + (-35 : ℝ) * 2 = 0 := by
    simpa using h00'
  linarith

/-- At the origin, the Euclidean action of the Jacobian Gram matrix differs from
the derivative of the polynomial least-squares objective gradient. -/
theorem jacobianGram_ne_hessianAtZero :
    Matrix.toEuclideanLin
        ((jacobianMatrix zeroPoint).transpose *
          jacobianMatrix zeroPoint) ≠
      fderiv ℝ (gradient objective) zeroPoint := by
  intro hEq
  apply normalMatrix_ne_hessianMatrix_atZero
  apply Matrix.toEuclideanLin.injective
  -- Rewrite both linear maps to the explicit normal and Hessian matrices.
  calc
    Matrix.toEuclideanLin (normalMatrix zeroPoint)
        = Matrix.toEuclideanLin
            ((jacobianMatrix zeroPoint).transpose *
              jacobianMatrix zeroPoint) := by
              rw [jacobian_transpose_mul]
    _ = fderiv ℝ (gradient objective) zeroPoint := hEq
    _ = Matrix.toEuclideanLin (hessianMatrix zeroPoint) := by
          exact fderiv_gradient_objective zeroPoint

end LeastSquares.PolynomialExample
