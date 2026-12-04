module

public import ReasLib.Optimization.Algorithms.TrustRegion.Dogleg
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

/-!
# Dogleg steps for a diagonal quadratic

For the objective `x₀² / 2 + x₁²` starting at `(1, 1)`, radius `1` gives
the same gradient boundary step for both dogleg methods. With radius `5 / 4`,
the dogleg and double-dogleg paths give distinct explicit boundary steps.
At either first double-dogleg iterate, the next Newton step is feasible
and reaches the minimizer at the origin.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

namespace TrustRegion.DiagonalQuadratic

/-- The coordinate point `(a, b)ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
def point (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- The quadratic objective `f(x) = (1 / 2) * x 0 ^ 2 + x 1 ^ 2`. -/
def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 : ℝ) / 2) * x 0 ^ (2 : ℕ) + x 1 ^ (2 : ℕ)

/-- The origin `(0, 0)ᵀ` in `ℝ²`. -/
def origin : EuclideanSpace ℝ (Fin 2) :=
  point 0 0

/-- The gradient `∇f(x) = (x 0, 2 * x 1)ᵀ` of the objective. -/
def gradient (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  point (x 0) ((2 : ℝ) * x 1)

/-- The starting point `x^(0) = (1, 1)ᵀ`. -/
def start : EuclideanSpace ℝ (Fin 2) :=
  point 1 1

/-- The Hessian approximation `diag(1, 2)` of the quadratic model. -/
def hessian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 : ℝ), 2]

/-- The Hessian approximation is symmetric. -/
theorem hessian_symm :
    hessian.IsSymm := by
  simp [hessian]

/-- The Hessian approximation is positive definite. -/
theorem hessian_posDef :
    hessian.PosDef := by
  rw [hessian, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- The trust-region subproblem at center `x` with positive radius `Δ` uses the
quadratic objective value and gradient at `x` and the fixed Hessian `diag(1, 2)`. -/
def subproblemAt
    (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ) : TrustRegionSubproblem 2 where
  fAtCenter := objective x
  gradient := gradient x
  hessianApprox := hessian
  hessianApprox_symm := hessian_symm
  radius := Δ
  radius_pos := hΔ

/-- The first iterate for both dogleg and double-dogleg when `Δ₀ = 1`. -/
def firstPointRadiusOne : EuclideanSpace ℝ (Fin 2) :=
  point (1 - 1 / Real.sqrt 5) (1 - 2 / Real.sqrt 5)

/-- The first dogleg iterate when `Δ₀ = 5 / 4`. -/
def doglegFirstPointRadiusFiveQuarters : EuclideanSpace ℝ (Fin 2) :=
  point ((7 : ℝ) / 17) (-(7 : ℝ) / 68)

/-- The first double-dogleg iterate when `Δ₀ = 5 / 4`. -/
def doubleDoglegFirstPointRadiusFiveQuarters : EuclideanSpace ℝ (Fin 2) :=
  point
    ((4 : ℝ) / 9 - Real.sqrt 5 / 18)
    (-(1 : ℝ) / 9 + Real.sqrt 5 / 36)

/-- The trust-region subproblem with initial radius `Δ₀ = 1`. -/
def initialRadiusOne : TrustRegionSubproblem 2 :=
  subproblemAt start 1 (by norm_num)

/-- The trust-region subproblem with initial radius `Δ₀ = 5 / 4`. -/
def initialRadiusFiveQuarters : TrustRegionSubproblem 2 :=
  subproblemAt start ((5 : ℝ) / 4) (by norm_num)

/-- The subproblem with `Δ₀ = 1` has a positive-definite Hessian approximation. -/
theorem initialRadiusOne_posDef :
    initialRadiusOne.hessianApprox.PosDef := by
  simpa [initialRadiusOne, subproblemAt] using
    hessian_posDef

/-- The subproblem with `Δ₀ = 5 / 4` has a positive-definite Hessian approximation. -/
theorem initialRadiusFiveQuarters_posDef :
    initialRadiusFiveQuarters.hessianApprox.PosDef := by
  simpa [initialRadiusFiveQuarters, subproblemAt] using
    hessian_posDef

/-- The updated trust-region subproblem centered at the first double-dogleg iterate for
`Δ₀ = 1`. -/
def nextRadiusOne : TrustRegionSubproblem 2 :=
  subproblemAt firstPointRadiusOne 1 (by norm_num)

/-- The updated trust-region subproblem centered at the first double-dogleg iterate for
`Δ₀ = 5 / 4`. -/
def nextRadiusFiveQuarters :
    TrustRegionSubproblem 2 :=
  subproblemAt
    doubleDoglegFirstPointRadiusFiveQuarters
    ((5 : ℝ) / 4)
    (by norm_num)

/-- The updated stage-one subproblem for `Δ₀ = 1` has a positive-definite Hessian
approximation. -/
theorem nextRadiusOne_posDef :
    nextRadiusOne.hessianApprox.PosDef := by
  simpa [nextRadiusOne, subproblemAt]
    using hessian_posDef

/-- The updated stage-one subproblem for `Δ₀ = 5 / 4` has a positive-definite Hessian
approximation. -/
theorem nextRadiusFiveQuarters_posDef :
    nextRadiusFiveQuarters.hessianApprox.PosDef := by
  simpa
      [nextRadiusFiveQuarters,
        subproblemAt]
    using hessian_posDef

/-- `√5` satisfies the defining square identity. -/
private theorem sqrtFive_sq : Real.sqrt 5 ^ (2 : ℕ) = 5 := by
  -- This records the only irrational arithmetic identity used in the concrete norm checks.
  exact Real.sq_sqrt (by norm_num)

/-- The Euclidean norm square of `(a, b)ᵀ` is `a^2 + b^2`. -/
theorem point_norm_sq (a b : ℝ) :
    ‖point a b‖ ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ) := by
  simpa [point, Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq (point a b)

/-- The starting gradient `(1, 2)ᵀ` has norm `√5`. -/
theorem start_gradient_norm :
    ‖gradient start‖ = Real.sqrt 5 := by
  have hsq :
      ‖gradient start‖ ^ (2 : ℕ) = 5 := by
    have hsq' := point_norm_sq 1 2
    norm_num at hsq'
    simpa [gradient, start, point] using
      hsq'
  have hnonneg : 0 ≤ ‖gradient start‖ := norm_nonneg _
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  -- The norm is the nonnegative square root of `5`.
  nlinarith [hsq, sqrtFive_sq]

/-- The initial curvature term `gᵀBg` is `9`. -/
theorem start_gradientCurvature_eq
    (Δ : ℝ) (hΔ : 0 < Δ) :
    (subproblemAt start Δ hΔ).gradientCurvature = 9 := by
  -- The starting gradient is `(1, 2)ᵀ` and the Hessian is `diag(1, 2)`.
  norm_num [TrustRegionSubproblem.gradientCurvature, subproblemAt,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, start, gradient, point, Matrix.diagonal, hessian]

/-- The inverse Hessian `diag(1, 1 / 2)` sends the gradient `(x₁, 2 x₂)ᵀ`
back to the center coordinates `(x₁, x₂)ᵀ`. -/
theorem inv_hessian_mulVec_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    (hessian⁻¹).mulVec (gradient x).ofLp = x.ofLp := by
  have hmul :
      hessian.mulVec x.ofLp = (gradient x).ofLp := by
    -- The diagonal Hessian acts coordinatewise as `(x₁, x₂) ↦ (x₁, 2 x₂)`.
    funext i
    rw [hessian, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [gradient, point]
  have hdet : IsUnit hessian.det := (Matrix.isUnit_iff_isUnit_det hessian).mp hessian_posDef.isUnit
  -- Apply `B⁻¹` to the already-normalized identity `B x = ∇f(x)`.
  calc
    (hessian⁻¹).mulVec (gradient x).ofLp
        = (hessian⁻¹).mulVec
            (hessian.mulVec x.ofLp) := by
            rw [← hmul]
    _ = ((hessian⁻¹) * hessian).mulVec x.ofLp :=
          by
            exact Matrix.mulVec_mulVec x.ofLp
              (hessian⁻¹) hessian
    _ = x.ofLp := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Every subproblem with positive radius has the
fixed positive-definite Hessian `diag(1, 2)`. -/
theorem subproblemAt_posDef
    (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ) :
    (subproblemAt x Δ hΔ).hessianApprox.PosDef := by
  -- The subproblem stores the fixed Hessian.
  simpa [subproblemAt] using hessian_posDef

/-- The literal Cauchy-scale minimum for `Δ₀ = 1` truncates
at the trust-region boundary. -/
private theorem radiusOneRatioMin_eq_one :
    min (((5 : ℝ) * Real.sqrt 5) / 9) 1 = 1 := by
  -- The ratio `5 * √5 / 9` is at least `1`, so the Cauchy scale saturates at the boundary.
  apply min_eq_right
  nlinarith [sqrtFive_sq, Real.sqrt_nonneg 5]

/-- For `Δ₀ = 1`, the Cauchy scale is `1` and the boundary
steepest-descent step is `(-1 / √5, -2 / √5)ᵀ`. -/
theorem initialRadiusOne_firstStepData :
    let P := initialRadiusOne
    P.cauchyPointScale = 1 ∧
      P.gradientBoundaryStep =
        point (-(1 : ℝ) / Real.sqrt 5) (-(2 : ℝ) / Real.sqrt 5) :=
  by
  dsimp [initialRadiusOne]
  have hgrad_norm :
      ‖(subproblemAt start 1 (by norm_num)).gradient‖ =
        Real.sqrt 5 := by
    -- The initial gradient is the same `(1, 2)ᵀ` vector as in the other radius case.
    simpa [subproblemAt] using start_gradient_norm
  have hcurv_eq :
      (subproblemAt start 1
        (by norm_num)).gradientCurvature = 9 :=
    start_gradientCurvature_eq 1 (by norm_num)
  have hscale :
      (subproblemAt start 1
        (by norm_num)).cauchyPointScale = 1 := by
    have hcurv :
        0 <
          (subproblemAt start 1
            (by norm_num)).gradientCurvature := by
      rw [hcurv_eq]
      norm_num
    have hgrad_cube :
        ‖(subproblemAt start 1
            (by norm_num)).gradient‖ ^ (3 : ℕ) =
          (5 : ℝ) * Real.sqrt 5 := by
      rw [hgrad_norm]
      calc
        Real.sqrt 5 ^ (3 : ℕ) = Real.sqrt 5 * (Real.sqrt 5 ^ (2 : ℕ)) := by ring
        _ = (5 : ℝ) * Real.sqrt 5 := by
              rw [sqrtFive_sq]
              ring
    have hratio_eq :
        ‖(subproblemAt start 1
              (by norm_num)).gradient‖ ^ (3 : ℕ) /
            ((subproblemAt start 1
                (by norm_num)).radius *
              (subproblemAt start 1
                (by norm_num)).gradientCurvature) =
          (5 : ℝ) * Real.sqrt 5 / 9 := by
      rw [hgrad_cube, hcurv_eq]
      norm_num [subproblemAt]
    -- Evaluate the minimum to obtain the boundary scale.
    rw [TrustRegionSubproblem.cauchyPointScale_eq_min_of_pos_curvature _ hcurv, hratio_eq,
      radiusOneRatioMin_eq_one]
  constructor
  · exact hscale
  · have hgrad :
        (subproblemAt start 1
          (by norm_num)).gradient ≠ 0 := by
        intro hzero
        have hzero0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hzero
        norm_num [subproblemAt, start,
          gradient, point] at hzero0
    have hnorm_vec : ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 := by
      -- The concrete gradient vector has the same norm as the starting gradient.
      simpa [subproblemAt, start,
        gradient, point] using hgrad_norm
    -- Rewrite the owner-level gradient boundary step to the normalized negative gradient.
    rw [TrustRegionSubproblem.gradientBoundaryStep_eq_of_ne_zero _ hgrad]
    ext i
    fin_cases i <;>
      simp [subproblemAt, start,
        gradient, point]
      <;> rw [hnorm_vec]
      <;> field_simp [Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 5 by norm_num)]

/-- For `Δ₀ = 5 / 4`, the Cauchy scale is
`4 * √5 / 9` and the Cauchy point is `(-5 / 9, -10 / 9)ᵀ`. -/
theorem initialRadiusFiveQuarters_cauchyData :
    let P := initialRadiusFiveQuarters
    P.cauchyPointScale = (4 : ℝ) * Real.sqrt 5 / 9 ∧
      P.cauchyPoint = point (-(5 : ℝ) / 9) (-(10 : ℝ) / 9) := by
  dsimp [initialRadiusFiveQuarters]
  have hgrad_norm :
      ‖(subproblemAt start ((5 : ℝ) / 4)
          (by norm_num)).gradient‖ = Real.sqrt 5 := by
    simpa [subproblemAt] using start_gradient_norm
  have hcurv_eq :
      (subproblemAt start ((5 : ℝ) / 4)
        (by norm_num)).gradientCurvature = 9 :=
    start_gradientCurvature_eq ((5 : ℝ) / 4) (by norm_num)
  have hscale :
      (subproblemAt start ((5 : ℝ) / 4)
        (by norm_num)).cauchyPointScale = (4 : ℝ) * Real.sqrt 5 / 9 := by
    have hcurv :
        0 <
          (subproblemAt start ((5 : ℝ) / 4)
            (by norm_num)).gradientCurvature := by
      rw [hcurv_eq]
      norm_num
    have hgrad_cube :
        ‖(subproblemAt start ((5 : ℝ) / 4)
            (by norm_num)).gradient‖ ^ (3 : ℕ) =
          (5 : ℝ) * Real.sqrt 5 := by
      rw [hgrad_norm]
      calc
        Real.sqrt 5 ^ (3 : ℕ) = Real.sqrt 5 * (Real.sqrt 5 ^ (2 : ℕ)) := by ring
        _ = (5 : ℝ) * Real.sqrt 5 := by rw [sqrtFive_sq]; ring
    have hratio_le_one : (4 : ℝ) * Real.sqrt 5 / 9 ≤ 1 := by
      nlinarith [sqrtFive_sq]
    have hmin : min ((4 : ℝ) * Real.sqrt 5 / 9) 1 = (4 : ℝ) * Real.sqrt 5 / 9 :=
      min_eq_left hratio_le_one
    have hratio_eq :
        ‖(subproblemAt start ((5 : ℝ) / 4)
              (by norm_num)).gradient‖ ^ (3 : ℕ) /
            ((subproblemAt start ((5 : ℝ) / 4)
                (by norm_num)).radius *
              (subproblemAt start ((5 : ℝ) / 4)
                (by norm_num)).gradientCurvature) =
          (4 : ℝ) * Real.sqrt 5 / 9 := by
      rw [hgrad_cube, hcurv_eq]
      norm_num [subproblemAt]
      ring
    rw [TrustRegionSubproblem.cauchyPointScale_eq_min_of_pos_curvature _ hcurv, hratio_eq, hmin]
  constructor
  · exact hscale
  · -- Expand the canonical Cauchy-point formula after fixing the concrete scale.
    have hgrad :
        (subproblemAt start ((5 : ℝ) / 4)
          (by norm_num)).gradient ≠ 0 := by
      intro hzero
      have hzero0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hzero
      norm_num [subproblemAt, start,
        gradient, point] at hzero0
    have hnorm_vec : ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 := by
      have hsq : ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ (2 : ℕ) = 5 := by
        have hsq' := point_norm_sq 1 2
        norm_num at hsq'
        simpa [point] using hsq'
      have hnonneg : 0 ≤ ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
      have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      have hle : ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ ≤ Real.sqrt 5 := by
        nlinarith [hsq, sqrtFive_sq]
      have hge : Real.sqrt 5 ≤ ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ := by
        nlinarith [hsq, sqrtFive_sq]
      exact le_antisymm hle hge
    rw [TrustRegionSubproblem.cauchyPoint_eq_of_ne_zero _ hgrad]
    rw [hscale]
    ext i
    fin_cases i <;>
      simp [subproblemAt, start,
        gradient, point, hessian]
      <;> rw [hnorm_vec]
      <;> field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 5)]
    all_goals ring_nf

/-- The Newton step of the concrete quadratic subproblem at
center `x` is exactly `-x`. -/
theorem newtonStep_eq_negCenter
    (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ) :
    let P := subproblemAt x Δ hΔ
    P.newtonStep (subproblemAt_posDef x Δ hΔ).isUnit = -x := by
  dsimp
  -- Rewrite the owner-level Newton step to the inverse-Hessian action in coordinates.
  have hstep :
      ((subproblemAt x Δ hΔ).newtonStep
          (subproblemAt_posDef x Δ hΔ).isUnit).ofLp =
        -((hessian⁻¹).mulVec (gradient x).ofLp) := by
    simpa [subproblemAt] using
      (subproblemAt x Δ hΔ).ofLp_newtonStep_eq_neg_mulVec_inv
        (subproblemAt_posDef x Δ hΔ).isUnit
  ext i
  fin_cases i
  · -- The first coordinate inverts the `1` entry of `diag(1, 2)` and becomes `-x 0`.
    have h0 := congrFun hstep 0
    simpa [inv_hessian_mulVec_gradient] using h0
  · -- The second coordinate inverts the `2` entry of `diag(1, 2)` and becomes `-x 1`.
    have h1 := congrFun hstep 1
    simpa [inv_hessian_mulVec_gradient] using h1

/-- For `Δ₀ = 5 / 4`, the canonical double-dogleg ratio is
`25 / 27`. -/
theorem initialRadiusFiveQuarters_gamma_eq :
    let P := initialRadiusFiveQuarters
    P.doubleDoglegGamma (initialRadiusFiveQuarters_posDef.isUnit)
      = (25 : ℝ) / 27 := by
  dsimp [initialRadiusFiveQuarters]
  have hgrad_norm :
      ‖(subproblemAt start ((5 : ℝ) / 4)
          (by norm_num)).gradient‖ = Real.sqrt 5 := by
    -- The concrete gradient stays `(1, 2)ᵀ`, so the norm data is unchanged.
    simpa [subproblemAt] using start_gradient_norm
  have hnorm_four :
      ‖(subproblemAt start ((5 : ℝ) / 4)
          (by norm_num)).gradient‖ ^ (4 : ℕ) = 25 := by
    rw [hgrad_norm]
    calc
      Real.sqrt 5 ^ (4 : ℕ) = (Real.sqrt 5 ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = 25 := by
            rw [sqrtFive_sq]
            norm_num
  have hcurv_eq :
      (subproblemAt start ((5 : ℝ) / 4)
        (by norm_num)).gradientCurvature = 9 :=
    start_gradientCurvature_eq ((5 : ℝ) / 4) (by norm_num)
  have hnewton_eq :
      (subproblemAt start ((5 : ℝ) / 4)
          (by norm_num)).newtonStep
          (subproblemAt_posDef
            start ((5 : ℝ) / 4) (by norm_num)).isUnit =
        -start := by
    -- The Newton step is the negative center for every concrete subproblem in this file.
    simpa using
      newtonStep_eq_negCenter
        start ((5 : ℝ) / 4) (by norm_num)
  have hnewton_dot :
      -dotProduct
          (subproblemAt start ((5 : ℝ) / 4)
            (by norm_num)).gradient.ofLp
          ((subproblemAt start ((5 : ℝ) / 4)
            (by norm_num)).newtonStep
            (subproblemAt_posDef
              start ((5 : ℝ) / 4) (by norm_num)).isUnit).ofLp =
        3 := by
    -- The denominator factor `-gᵀ sᴺ` reduces to `3` for `g = (1, 2)` and `sᴺ = (-1, -1)`.
    rw [hnewton_eq]
    norm_num [subproblemAt, start,
      gradient, point, dotProduct, Fin.sum_univ_two]
  -- Evaluate the double-dogleg ratio on the explicit quadratic data.
  rw [TrustRegionSubproblem.doubleDoglegGamma, hnorm_four, hcurv_eq, hnewton_dot]
  norm_num

/-- If `‖x‖ ≤ Δ`, then the Newton step `-x` is feasible for
the concrete subproblem centered at `x`. -/
theorem negCenter_mem_feasibleSet_of_norm_le
    (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ) (hx : ‖x‖ ≤ Δ) :
    let P := subproblemAt x Δ hΔ
    (-x) ∈ P.feasibleSet := by
  dsimp
  -- Feasibility is exactly the trust-region norm bound, and `‖-x‖ = ‖x‖`.
  rw [TrustRegionSubproblem.mem_feasibleSet_iff]
  simpa [subproblemAt] using hx

/-- For the quadratic `f(x) = x₀² / 2 + x₁²` at `(1, 1)ᵀ` with radius one, the Cauchy
scale is one and both dogleg methods take the gradient boundary step to
`(1 - 1 / √5, 1 - 2 / √5)ᵀ`. -/
theorem firstIterate_radiusOne :
    let P := initialRadiusOne
    P.cauchyPointScale = 1 ∧
      firstPointRadiusOne = start + P.gradientBoundaryStep :=
  by
  dsimp
  rcases initialRadiusOne_firstStepData with ⟨hscale, hstep⟩
  constructor
  · exact hscale
  · -- Translate the explicit boundary step back to the iterate formula at the starting point.
    rw [hstep]
    ext i
    fin_cases i <;>
      simp [firstPointRadiusOne, start,
        point]
      <;> ring_nf

/-- For the quadratic `f(x) = x₀² / 2 + x₁²` at `(1, 1)ᵀ` with radius `5 / 4`, the
Cauchy scale is below one and the second dogleg segment reaches the boundary at
`(7 / 17, -7 / 68)ᵀ` after translation by the starting point. -/
theorem dogleg_firstIterate_radiusFiveQuarters :
    let P := initialRadiusFiveQuarters
    P.cauchyPointScale < 1 ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        doglegFirstPointRadiusFiveQuarters =
          start +
            P.doglegPath
              (initialRadiusFiveQuarters_posDef.isUnit)
              (1 + θ) ∧
          dist start
            doglegFirstPointRadiusFiveQuarters = P.radius := by
  dsimp
  rcases initialRadiusFiveQuarters_cauchyData with ⟨hscale, hcauchy⟩
  have hscale_lt : (4 : ℝ) * Real.sqrt 5 / 9 < 1 := by
    -- The Cauchy point is strictly inside the radius-`5/4` trust region.
    nlinarith [sqrtFive_sq, Real.sqrt_nonneg 5]
  constructor
  · rw [hscale]
    exact hscale_lt
  · refine ⟨(5 : ℝ) / 68, ?_, ?_, ?_⟩
    · constructor <;> norm_num
    · -- Move to the second dogleg branch and evaluate the affine interpolation in coordinates.
      have hnewton_eq :
          initialRadiusFiveQuarters.newtonStep
              (initialRadiusFiveQuarters_posDef.isUnit) =
            -start := by
        simpa [initialRadiusFiveQuarters] using
          newtonStep_eq_negCenter
            start ((5 : ℝ) / 4) (by norm_num)
      rw [TrustRegionSubproblem.doglegPath_eq_cauchyPoint_add_smul_of_one_lt _ _ _
        (by norm_num)]
      rw [hcauchy, hnewton_eq]
      ext i
      fin_cases i <;>
        simp [doglegFirstPointRadiusFiveQuarters, start,
          point]
        <;> ring_nf
    · -- The explicit iterate lies on the trust-region boundary because its displacement norm is
      -- exactly `5 / 4`.
      rw [dist_eq_norm]
      have hsq :
          ‖start - doglegFirstPointRadiusFiveQuarters‖ ^
              (2 : ℕ) =
            ((5 : ℝ) / 4) ^ (2 : ℕ) := by
        rw [show
            start - doglegFirstPointRadiusFiveQuarters =
              point ((10 : ℝ) / 17) ((75 : ℝ) / 68) by
              ext i
              fin_cases i <;>
                simp [start,
                  doglegFirstPointRadiusFiveQuarters, point]
                <;> ring]
        rw [point_norm_sq]
        norm_num
      have hnonneg :
          0 ≤ ‖start - doglegFirstPointRadiusFiveQuarters‖ :=
        norm_nonneg _
      have hdist :
          ‖start - doglegFirstPointRadiusFiveQuarters‖ =
            (5 : ℝ) / 4 := by
        nlinarith
      simpa [initialRadiusFiveQuarters, subproblemAt]
        using hdist

/-- At radius `5 / 4`, the Cauchy scale is below one and the second double-dogleg
segment with the model’s double-dogleg ratio reaches the boundary at the translated point
`(4 / 9 - √5 / 18, -1 / 9 + √5 / 36)ᵀ`. -/
theorem doubleDogleg_firstIterate_radiusFiveQuarters :
    let P := initialRadiusFiveQuarters
    P.cauchyPointScale < 1 ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        doubleDoglegFirstPointRadiusFiveQuarters =
          start +
            P.doubleDoglegPath
              (initialRadiusFiveQuarters_posDef.isUnit)
              (P.doubleDoglegGamma
              (initialRadiusFiveQuarters_posDef.isUnit))
              (1 + θ) ∧
          dist start
            doubleDoglegFirstPointRadiusFiveQuarters = P.radius := by
  dsimp
  rcases initialRadiusFiveQuarters_cauchyData with ⟨hscale, hcauchy⟩
  have hscale_lt : (4 : ℝ) * Real.sqrt 5 / 9 < 1 := by
    -- The same strict inequality places the iterate on the second double-dogleg leg.
    nlinarith [sqrtFive_sq, Real.sqrt_nonneg 5]
  constructor
  · rw [hscale]
    exact hscale_lt
  · let θ : ℝ := (3 : ℝ) * Real.sqrt 5 / 20
    have hθ_nonneg : 0 ≤ θ := by
      -- The witness is a positive multiple of `√5`.
      dsimp [θ]
      positivity
    have hθ_pos : 0 < θ := by
      -- This keeps the point strictly on the second path segment.
      dsimp [θ]
      positivity
    have hθ_le_one : θ ≤ 1 := by
      -- Squaring shows `3 * √5 / 20 ≤ 1`.
      dsimp [θ]
      nlinarith [sqrtFive_sq, Real.sqrt_nonneg 5]
    refine ⟨θ, ⟨hθ_nonneg, hθ_le_one⟩, ?_, ?_⟩
    · -- Evaluate the second segment at the computed ratio.
      have hnewton_eq :
          initialRadiusFiveQuarters.newtonStep
              (initialRadiusFiveQuarters_posDef.isUnit) =
            -start := by
        simpa [initialRadiusFiveQuarters] using
          newtonStep_eq_negCenter
            start ((5 : ℝ) / 4) (by norm_num)
      rw [initialRadiusFiveQuarters_gamma_eq]
      rw [TrustRegionSubproblem.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two
        _ _ _ _ (by linarith [hθ_pos]) (by linarith [hθ_le_one])]
      rw [hcauchy, TrustRegionSubproblem.doubleDoglegIntermediateNewtonStep, hnewton_eq]
      ext i
      fin_cases i <;>
        simp [doubleDoglegFirstPointRadiusFiveQuarters,
          start, point, θ]
        <;> field_simp [Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 5 by norm_num)]
        <;> ring_nf
    · -- The explicit iterate again lies on the trust-region boundary.
      rw [dist_eq_norm]
      have hsq :
          ‖start -
              doubleDoglegFirstPointRadiusFiveQuarters‖ ^ (2 : ℕ) =
            ((5 : ℝ) / 4) ^ (2 : ℕ) := by
        rw [show
            start -
                doubleDoglegFirstPointRadiusFiveQuarters =
              point
                ((5 : ℝ) / 9 + Real.sqrt 5 / 18)
                ((10 : ℝ) / 9 - Real.sqrt 5 / 36) by
              ext i
              fin_cases i <;>
                simp [start,
                  doubleDoglegFirstPointRadiusFiveQuarters,
                  point]
                <;> ring]
        rw [point_norm_sq]
        nlinarith [sqrtFive_sq]
      have hnonneg :
          0 ≤
            ‖start -
                doubleDoglegFirstPointRadiusFiveQuarters‖ :=
        norm_nonneg _
      have hdist :
          ‖start -
              doubleDoglegFirstPointRadiusFiveQuarters‖ =
            (5 : ℝ) / 4 := by
        nlinarith
      simpa [initialRadiusFiveQuarters, subproblemAt]
        using hdist

/-- The `Δ₀ = 1` second double-dogleg iterate for the quadratic objective
`f(x) = (1 / 2) * x 0 ^ 2 + x 1 ^ 2`, starting point `(1, 1)ᵀ`, and initial trust-region radius
`Δ₀ = 1`, the updated stage-one subproblem at the first double-dogleg iterate
`x^(1) = (1 - 1 / √5, 1 - 2 / √5)ᵀ` has a feasible Newton step, and that Newton step sends
`x^(1)` to `x^(2) = (0, 0)ᵀ`. -/
theorem doubleDogleg_secondIterate_radiusOne :
    let P := nextRadiusOne
    let hP := nextRadiusOne_posDef
    P.newtonStep (hP.isUnit) ∈ P.feasibleSet ∧
      firstPointRadiusOne +
          P.newtonStep (hP.isUnit) =
        origin := by
  dsimp
  have hstep :
      nextRadiusOne.newtonStep
          (nextRadiusOne_posDef.isUnit) =
        -firstPointRadiusOne := by
    -- The stage-one Newton step is still `-center`.
    simpa [nextRadiusOne] using
      newtonStep_eq_negCenter
        firstPointRadiusOne 1 (by norm_num)
  have hcenter_le :
      ‖firstPointRadiusOne‖ ≤ 1 := by
    -- The first iterate for `Δ₀ = 1` lies inside the radius-`1` trust region.
    have hsq :
        ‖firstPointRadiusOne‖ ^ (2 : ℕ) =
          3 - 6 / Real.sqrt 5 := by
      rw [firstPointRadiusOne, point_norm_sq]
      field_simp [Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 5 by norm_num)]
      nlinarith [sqrtFive_sq]
    have hnonneg : 0 ≤ ‖firstPointRadiusOne‖ := norm_nonneg _
    have hsq_le : ‖firstPointRadiusOne‖ ^ (2 : ℕ) ≤ 1 := by
      have haux : 3 - 6 / Real.sqrt 5 ≤ 1 := by
        have hsqrt_pos : 0 < Real.sqrt 5 := by
          positivity
        have hbound : 2 * Real.sqrt 5 ≤ 6 := by
          nlinarith [sqrtFive_sq, Real.sqrt_nonneg 5]
        have hbound' : 2 ≤ 6 / Real.sqrt 5 := by
          exact (le_div_iff₀ hsqrt_pos).2 (by simpa [mul_comm] using hbound)
        linarith
      rw [hsq]
      exact haux
    nlinarith
  constructor
  · rw [hstep]
    exact negCenter_mem_feasibleSet_of_norm_le
      firstPointRadiusOne 1 (by norm_num) hcenter_le
  · rw [hstep]
    -- Adding the Newton step `-x^(1)` cancels the stage-one center.
    ext i
    fin_cases i <;>
      simp [firstPointRadiusOne, origin, point]

/-- For the quadratic objective
`f(x) = (1 / 2) * x 0 ^ 2 + x 1 ^ 2`, starting point `(1, 1)ᵀ`, and initial trust-region radius
`Δ₀ = 5 / 4`, the updated stage-one subproblem at the first double-dogleg iterate
`x^(1) = (4 / 9 - √5 / 18, -1 / 9 + √5 / 36)ᵀ` has a feasible Newton step, and that Newton
step sends `x^(1)` to `x^(2) = (0, 0)ᵀ`. -/
theorem doubleDogleg_secondIterate_radiusFiveQuarters :
    let P := nextRadiusFiveQuarters
    let hP :=
      nextRadiusFiveQuarters_posDef
    P.newtonStep (hP.isUnit) ∈ P.feasibleSet ∧
      doubleDoglegFirstPointRadiusFiveQuarters +
          P.newtonStep (hP.isUnit) =
        origin := by
  dsimp
  have hstep :
      nextRadiusFiveQuarters.newtonStep
          (nextRadiusFiveQuarters_posDef.isUnit) =
        -doubleDoglegFirstPointRadiusFiveQuarters := by
    -- The same Newton-step formula applies after translating the subproblem center.
    simpa [nextRadiusFiveQuarters] using
      newtonStep_eq_negCenter
        doubleDoglegFirstPointRadiusFiveQuarters ((5 : ℝ) / 4) (by norm_num)
  have hcenter_le :
      ‖doubleDoglegFirstPointRadiusFiveQuarters‖ ≤ (5 : ℝ) / 4 := by
    -- The explicit first double-dogleg iterate is well inside the radius-`5/4` trust region.
    have hsq :
        ‖doubleDoglegFirstPointRadiusFiveQuarters‖ ^ (2 : ℕ) =
          (11 : ℝ) / 48 - Real.sqrt 5 / 18 := by
      rw [doubleDoglegFirstPointRadiusFiveQuarters,
        point_norm_sq]
      field_simp [Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 5 by norm_num)]
      nlinarith [sqrtFive_sq]
    have hnonneg : 0 ≤ ‖doubleDoglegFirstPointRadiusFiveQuarters‖ := norm_nonneg _
    have hsq_le :
        ‖doubleDoglegFirstPointRadiusFiveQuarters‖ ^ (2 : ℕ) ≤
          ((5 : ℝ) / 4) ^ (2 : ℕ) := by
      nlinarith [hsq, sqrtFive_sq, Real.sqrt_nonneg 5]
    nlinarith
  constructor
  · rw [hstep]
    exact negCenter_mem_feasibleSet_of_norm_le
      doubleDoglegFirstPointRadiusFiveQuarters ((5 : ℝ) / 4)
      (by norm_num) hcenter_le
  · rw [hstep]
    -- Adding `-x^(1)` sends the first double-dogleg iterate to the origin.
    ext i
    fin_cases i <;>
      simp [doubleDoglegFirstPointRadiusFiveQuarters, origin, point]

end TrustRegion.DiagonalQuadratic
