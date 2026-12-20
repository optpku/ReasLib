/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Function.Iterate
public import ReasLib.Optimization.EqualityConstrained.NullSpace

/-!
# Null-space projected gradient for equality constraints

A QR factorization of the transposed constraint Jacobian supplies an orthonormal
null-space basis. The run uses the negative projected gradient as its search
direction and tests the reduced gradient norm against the stopping tolerance.

Continuing iterations try dyadically reduced step sizes. For each trial, fixed
QR factors determine a bounded sequence of corrections `y ↦ y - Y (R⁻¹ C(y))`.
The run records the first step size and the first positive correction count
that bring the constraint residual within tolerance and strictly decrease the
objective.
-/

@[expose] public section

noncomputable section

namespace EqualityConstrained.ProjectedGradient

variable {ambientDim constraintDim tangentDim : ℕ}

/-- The Jacobian transpose `∇ C(x)ᵀ` of a vector constraint map `C : ℝ^n → ℝ^m`, written as an
`ambientDim × constraintDim` matrix in the standard Euclidean bases. -/
def jacobianTranspose
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (x : EuclideanSpace ℝ (Fin ambientDim)) :
    Matrix (Fin ambientDim) (Fin constraintDim) ℝ :=
  (LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin ambientDim) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin constraintDim) ℝ).toBasis
      (fderiv ℝ constraint x).toLinearMap).transpose

/-- Unfolding `jacobianTranspose constraint x` gives the transpose of the matrix of
`fderiv ℝ constraint x` in the standard Euclidean bases. -/
theorem jacobianTranspose_eq
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (x : EuclideanSpace ℝ (Fin ambientDim)) :
    jacobianTranspose constraint x =
      (LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin ambientDim) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin constraintDim) ℝ).toBasis
          (fderiv ℝ constraint x).toLinearMap).transpose :=
  rfl

/-- The fixed-factor correction map for a constraint `C` sends `y` to
`y - Y (R⁻¹ C(y))`. The matrix inverse is total, and a projected-gradient run
separately requires `R` to be nonsingular at active stages. -/
def correction
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (Y : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (R : Matrix (Fin constraintDim) (Fin constraintDim) ℝ) :
    EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin ambientDim) :=
  fun y ↦
    y -
      Matrix.toEuclideanLin Y
        (Matrix.toEuclideanLin
          ((R⁻¹) : Matrix (Fin constraintDim) (Fin constraintDim) ℝ)
          (constraint y))

/-- At `y`, the fixed-factor correction has value `y - Y (R⁻¹ C(y))`. -/
theorem correction_eq
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (Y : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (R : Matrix (Fin constraintDim) (Fin constraintDim) ℝ)
    (y : EuclideanSpace ℝ (Fin ambientDim)) :
    correction constraint Y R y =
      y -
        Matrix.toEuclideanLin Y
          (Matrix.toEuclideanLin
            ((R⁻¹) : Matrix (Fin constraintDim) (Fin constraintDim) ℝ)
            (constraint y)) :=
  rfl

/-- A corrected point `y` is accepted relative to `x` when the constraint residual
satisfies `‖C(y)‖ ≤ ε̄` and the objective strictly decreases, `f(y) < f(x)`. -/
def IsCorrectionAccepted
    (objective : EuclideanSpace ℝ (Fin ambientDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (correctionTolerance : ℝ) (x y : EuclideanSpace ℝ (Fin ambientDim)) : Prop :=
  ‖constraint y‖ ≤ correctionTolerance ∧
    objective y < objective x

/-- Correction acceptance is equivalent to the residual bound and strict objective decrease. -/
theorem isCorrectionAccepted_iff
    (objective : EuclideanSpace ℝ (Fin ambientDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (correctionTolerance : ℝ) (x y : EuclideanSpace ℝ (Fin ambientDim)) :
    IsCorrectionAccepted objective constraint correctionTolerance x y ↔
      ‖constraint y‖ ≤ correctionTolerance ∧
        objective y < objective x :=
  Iff.rfl

/-- A trial from `x + α • d` is accepted at `y` after exactly `i` fixed-factor corrections
using `Y` and `R`, where `0 < i ≤ N`. Every earlier correction iterate, including the initial
trial point, fails the acceptance test. The point `y` satisfies `‖C(y)‖ ≤ ε̄` and `f(y) < f(x)`. -/
def IsAcceptedTrial
    (objective : EuclideanSpace ℝ (Fin ambientDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (correctionTolerance : ℝ) (maxCorrectionSteps : ℕ)
    (Y : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (R : Matrix (Fin constraintDim) (Fin constraintDim) ℝ)
    (x d : EuclideanSpace ℝ (Fin ambientDim)) (α : ℝ) (correctionCount : ℕ)
    (y : EuclideanSpace ℝ (Fin ambientDim)) : Prop :=
  0 < correctionCount ∧
    correctionCount ≤ maxCorrectionSteps ∧
    y =
      Nat.iterate
        (correction constraint Y R)
        correctionCount
        (x + α • d) ∧
    (∀ j, j < correctionCount →
      ¬ IsCorrectionAccepted
          objective
          constraint
          correctionTolerance
          x
          (Nat.iterate
            (correction constraint Y R)
            j
            (x + α • d))) ∧
    IsCorrectionAccepted
      objective
      constraint
      correctionTolerance
      x
      y

/-- Trial acceptance is equivalent to a positive bounded correction count, the specified
correction iterate, rejection at every earlier count, and acceptance of the final point. -/
theorem isAcceptedTrial_iff
    (objective : EuclideanSpace ℝ (Fin ambientDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (correctionTolerance : ℝ) (maxCorrectionSteps : ℕ)
    (Y : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (R : Matrix (Fin constraintDim) (Fin constraintDim) ℝ)
    (x d : EuclideanSpace ℝ (Fin ambientDim)) (α : ℝ) (correctionCount : ℕ)
    (y : EuclideanSpace ℝ (Fin ambientDim)) :
    IsAcceptedTrial
        objective constraint correctionTolerance maxCorrectionSteps Y R x d α correctionCount y ↔
      0 < correctionCount ∧
        correctionCount ≤ maxCorrectionSteps ∧
        y =
          Nat.iterate
            (correction constraint Y R)
            correctionCount
            (x + α • d) ∧
        (∀ j, j < correctionCount →
          ¬ IsCorrectionAccepted
              objective
              constraint
              correctionTolerance
              x
              (Nat.iterate
                (correction constraint Y R)
                j
                (x + α • d))) ∧
        IsCorrectionAccepted
          objective
          constraint
          correctionTolerance
          x
          y :=
  Iff.rfl

/-- The feasible set of the equality-constrained system `constraint x = 0`. -/
def feasibleSet
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim)) :
    Set (EuclideanSpace ℝ (Fin ambientDim)) :=
  {x | constraint x = 0}

/-- A point belongs to the feasible set exactly when the constraint vanishes there. -/
theorem mem_feasibleSet_iff
    (constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim))
    (x : EuclideanSpace ℝ (Fin ambientDim)) :
    x ∈ feasibleSet constraint ↔ constraint x = 0 :=
  Iff.rfl

/-- A run of null-space projected gradient for a real Euclidean equality constraint `C`.
It starts from a feasible point `x₁`, with stopping tolerance `ε ≥ 0`, correction
tolerance `ε̄ > 0`, and a positive correction bound `N`. At active stages `k ≥ 1`,
the objective and constraint are differentiable at `x_k`. The QR factors satisfy
`∇ C(x_k)ᵀ = Y_k R_k`, with `R_k` upper triangular and nonsingular and `[Y_k  Z_k]`
an orthogonal block decomposition satisfying `Y_k Y_kᵀ + Z_k Z_kᵀ = 1`.
The reduced gradient is `ḡ_k = Z_kᵀ ∇ f(x_k)`. The next stage is active exactly when
the present stage is active and `ε < ‖ḡ_k‖`. On continuing stages the run records
`d_k = -Z_k ḡ_k`, a positive initial trial step, and the first dyadic step for which a
positive number of corrections bounded by `N` gives an accepted point. Each correction
uses `Y_k` and `R_k`. The accepted point `y_k` satisfies the residual bound and strictly
decreases the objective, every earlier correction iterate fails acceptance, and
`x_(k + 1) = y_k`. -/
structure Run (ambientDim constraintDim tangentDim : ℕ) where
  objective : EuclideanSpace ℝ (Fin ambientDim) → ℝ
  constraint : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin constraintDim)
  tolerance : ℝ
  correctionTolerance : ℝ
  maxCorrectionSteps : ℕ
  initialPoint : EuclideanSpace ℝ (Fin ambientDim)
  active : ℕ → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin ambientDim)
  yFactor : ℕ → Matrix (Fin ambientDim) (Fin constraintDim) ℝ
  zFactor : ℕ → Matrix (Fin ambientDim) (Fin tangentDim) ℝ
  rFactor : ℕ → Matrix (Fin constraintDim) (Fin constraintDim) ℝ
  reducedGradient : ℕ → EuclideanSpace ℝ (Fin tangentDim)
  direction : ℕ → EuclideanSpace ℝ (Fin ambientDim)
  initialStep : ℕ → ℝ
  backtrackingCount : ℕ → ℕ
  stepSize : ℕ → ℝ
  correctionCount : ℕ → ℕ
  acceptedTrial : ℕ → EuclideanSpace ℝ (Fin ambientDim)
  qrBlockSize : constraintDim + tangentDim = ambientDim
  tolerance_nonneg : 0 ≤ tolerance
  correctionTolerance_pos : 0 < correctionTolerance
  maxCorrectionSteps_pos : 0 < maxCorrectionSteps
  initialPoint_mem : initialPoint ∈ feasibleSet constraint
  active_one : active 1
  iterate_one : iterate 1 = initialPoint
  active_succ_iff :
    ∀ k, 1 ≤ k →
      (active (k + 1) ↔ active k ∧ tolerance < ‖reducedGradient k‖)
  objectiveDifferentiableAt :
    ∀ k, 1 ≤ k → active k → DifferentiableAt ℝ objective (iterate k)
  constraintDifferentiableAt :
    ∀ k, 1 ≤ k → active k → DifferentiableAt ℝ constraint (iterate k)
  qrFactorization :
    ∀ k, 1 ≤ k → active k →
      jacobianTranspose constraint (iterate k) =
        yFactor k * rFactor k
  rFactor_upperTriangular :
    ∀ k, 1 ≤ k → active k →
      (rFactor k).BlockTriangular id
  yFactor_orthonormal :
    ∀ k, 1 ≤ k → active k →
      (yFactor k).transpose * yFactor k = 1
  yz_orthogonal :
    ∀ k, 1 ≤ k → active k →
      (yFactor k).transpose * zFactor k = 0
  zFactor_orthonormal :
    ∀ k, 1 ≤ k → active k →
      (zFactor k).transpose * zFactor k = 1
  orthogonalDecomposition :
    ∀ k, 1 ≤ k → active k →
      yFactor k * (yFactor k).transpose +
          zFactor k * (zFactor k).transpose =
        1
  rFactor_nonsingular :
    ∀ k, 1 ≤ k → active k →
      IsUnit (Matrix.det (rFactor k))
  reducedGradient_eq :
    ∀ k, 1 ≤ k → active k →
      reducedGradient k =
        NullSpace.reducedGradient
          (zFactor k)
          (gradient objective (iterate k))
  direction_eq :
    ∀ k, 1 ≤ k → active (k + 1) →
      direction k =
        NullSpace.direction (zFactor k) (reducedGradient k)
  initialStep_pos :
    ∀ k, 1 ≤ k → active (k + 1) → 0 < initialStep k
  stepSize_eq :
    ∀ k, 1 ≤ k → active (k + 1) →
      stepSize k = initialStep k / (2 : ℝ) ^ backtrackingCount k
  earlierBacktrackingRejected :
    ∀ k, 1 ≤ k → active k → active (k + 1) →
      ∀ b, b < backtrackingCount k →
        ∀ i, i ≤ maxCorrectionSteps →
          ∀ y,
            ¬ IsAcceptedTrial
                objective
                constraint
                correctionTolerance
                maxCorrectionSteps
                (yFactor k)
                (rFactor k)
                (iterate k)
                (direction k)
                (initialStep k / (2 : ℝ) ^ b)
                i
                y
  acceptedTrial_spec :
    ∀ k, 1 ≤ k → active k → active (k + 1) →
      IsAcceptedTrial
        objective
        constraint
        correctionTolerance
        maxCorrectionSteps
        (yFactor k)
        (rFactor k)
        (iterate k)
        (direction k)
        (stepSize k)
        (correctionCount k)
        (acceptedTrial k)
  iterate_succ :
    ∀ k, 1 ≤ k → active (k + 1) →
      iterate (k + 1) = acceptedTrial k

namespace Run

/-- The iterate sequence `x_k` recorded by the run. -/
def toIterates
    (method : Run ambientDim constraintDim tangentDim) :
    ℕ → EuclideanSpace ℝ (Fin ambientDim) :=
  method.iterate

/-- The iterate sequence evaluated at `k` gives the recorded iterate `x_k`. -/
theorem toIterates_apply
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) :
    method.toIterates k = method.iterate k :=
  rfl

/-- The trial point at index `k` is `x_k + α_k • d_k`. -/
def trialPointAt
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) : EuclideanSpace ℝ (Fin ambientDim) :=
  method.iterate k + method.stepSize k • method.direction k

/-- The recorded trial point is the current iterate plus the scaled search direction. -/
theorem trialPointAt_eq
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) :
    method.trialPointAt k = method.iterate k + method.stepSize k • method.direction k :=
  rfl

/-- The correction map at index `k` uses the recorded factors `Y_k` and `R_k`. -/
def correctionMapAt
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) : EuclideanSpace ℝ (Fin ambientDim) → EuclideanSpace ℝ (Fin ambientDim) :=
  correction method.constraint (method.yFactor k) (method.rFactor k)

/-- The correction map at index `k` is the fixed-factor correction for `C`, `Y_k`, and `R_k`. -/
theorem correctionMapAt_eq
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) :
    method.correctionMapAt k =
      correction method.constraint (method.yFactor k) (method.rFactor k) :=
  rfl

/-- The reduced-gradient stopping test at index `k` is `‖ḡ_k‖ ≤ ε`. -/
def terminatedAt
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) : Prop :=
  ‖method.reducedGradient k‖ ≤ method.tolerance

/-- The stopping predicate is equivalent to the reduced-gradient norm being at most the tolerance. -/
theorem terminatedAt_iff
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) :
    method.terminatedAt k ↔ ‖method.reducedGradient k‖ ≤ method.tolerance :=
  Iff.rfl

/-- The initial point belongs to the zero set of the constraint. -/
theorem initialPoint_mem_feasibleSet
    (method : Run ambientDim constraintDim tangentDim)
    :
    method.initialPoint ∈ feasibleSet method.constraint :=
  method.initialPoint_mem

/-- The constraint vanishes at the initial point. -/
theorem constraint_initialPoint_eq_zero
    (method : Run ambientDim constraintDim tangentDim) :
    method.constraint method.initialPoint = 0 :=
  (mem_feasibleSet_iff method.constraint method.initialPoint).1
    method.initialPoint_mem

/-- For `k ≥ 1`, stage `k + 1` is active exactly when stage `k` is active and its
reduced-gradient stopping test fails. -/
theorem active_succ_iff_not_terminatedAt
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) :
    method.active (k + 1) ↔ method.active k ∧ ¬ method.terminatedAt k := by
  simpa [terminatedAt, not_le] using method.active_succ_iff k hk

/-- For `k ≥ 1`, activity at stage `k + 1` implies activity at stage `k`. -/
theorem active_of_active_succ
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    method.active k :=
  (method.active_succ_iff_not_terminatedAt hk).1 hactive |>.1

/-- At each active stage `k ≥ 1`, the objective is differentiable at `x_k`. -/
theorem objectiveDifferentiableAt_of_active
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    DifferentiableAt ℝ method.objective (method.iterate k) :=
  method.objectiveDifferentiableAt k hk hactive

/-- At each active stage `k ≥ 1`, the constraint is differentiable at `x_k`. -/
theorem constraintDifferentiableAt_of_active
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    DifferentiableAt ℝ method.constraint (method.iterate k) :=
  method.constraintDifferentiableAt k hk hactive

/-- The QR factor `R_k` is upper triangular at every active stage `k ≥ 1`. -/
theorem rFactor_upperTriangular_of_active
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    (method.rFactor k).BlockTriangular id :=
  method.rFactor_upperTriangular k hk hactive

/-- At each active stage `k ≥ 1`, the transposed constraint Jacobian factors as
`∇ C(x_k)ᵀ = Y_k R_k`. -/
theorem qrFactorization_of_active
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    jacobianTranspose method.constraint (method.iterate k) =
      method.yFactor k * method.rFactor k :=
  method.qrFactorization k hk hactive

/-- At each active stage `k ≥ 1`, the reduced gradient is `ḡ_k = Z_kᵀ ∇ f(x_k)`. -/
theorem reducedGradient_eq_of_active
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.reducedGradient k =
      NullSpace.reducedGradient
        (method.zFactor k)
        (gradient method.objective (method.iterate k)) :=
  method.reducedGradient_eq k hk hactive

/-- For `k ≥ 1` with stage `k + 1` active, the correction factor `R_k` is nonsingular. -/
theorem rFactor_nonsingular_of_active_succ
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    IsUnit (Matrix.det (method.rFactor k)) :=
  method.rFactor_nonsingular k hk (method.active_of_active_succ hk hactive)

/-- For `k ≥ 1` with stage `k + 1` active, the search direction is `d_k = -Z_k ḡ_k`. -/
theorem direction_eq_of_active_succ
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    method.direction k =
      NullSpace.direction (method.zFactor k) (method.reducedGradient k) :=
  method.direction_eq k hk hactive

/-- For `k ≥ 1` with stage `k + 1` active, the accepted step size is the initial trial
step divided by two to the recorded backtracking exponent. -/
theorem stepSize_eq_initialStep_div_pow
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    method.stepSize k = method.initialStep k / (2 : ℝ) ^ method.backtrackingCount k :=
  method.stepSize_eq k hk hactive

/-- For `k ≥ 1` with stage `k + 1` active, every earlier dyadic trial step fails to
produce an accepted point within the correction bound. -/
theorem earlierBacktrackingExponent_notAccepted
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1))
    {b i : ℕ} (hb : b < method.backtrackingCount k)
    (hi : i ≤ method.maxCorrectionSteps) (y : EuclideanSpace ℝ (Fin ambientDim)) :
    ¬ IsAcceptedTrial
        method.objective
        method.constraint
        method.correctionTolerance
        method.maxCorrectionSteps
        (method.yFactor k)
        (method.rFactor k)
        (method.iterate k)
        (method.direction k)
        (method.initialStep k / (2 : ℝ) ^ b)
        i
        y :=
  method.earlierBacktrackingRejected
    k
    hk
    (method.active_of_active_succ hk hactive)
    hactive
    b
    hb
    i
    hi
    y

/-- For `k ≥ 1` with stage `k + 1` active, the recorded trial satisfies the bounded
first-acceptance correction contract. -/
theorem acceptedTrial_isAccepted
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    IsAcceptedTrial
      method.objective
      method.constraint
      method.correctionTolerance
      method.maxCorrectionSteps
      (method.yFactor k)
      (method.rFactor k)
      (method.iterate k)
      (method.direction k)
      (method.stepSize k)
      (method.correctionCount k)
      (method.acceptedTrial k) :=
  method.acceptedTrial_spec
    k
    hk
    (method.active_of_active_succ hk hactive)
    hactive

/-- At any index `k`, trial acceptance is equivalent to a positive bounded correction
count, the specified iterate of the stage correction map, failure at all earlier correction
iterates, and final acceptance relative to `x_k`. -/
theorem acceptedTrial_spec_iff
    (method : Run ambientDim constraintDim tangentDim)
    (k : ℕ) :
    IsAcceptedTrial
        method.objective
        method.constraint
        method.correctionTolerance
        method.maxCorrectionSteps
        (method.yFactor k)
        (method.rFactor k)
        (method.iterate k)
        (method.direction k)
        (method.stepSize k)
        (method.correctionCount k)
        (method.acceptedTrial k) ↔
      0 < method.correctionCount k ∧
        method.correctionCount k ≤ method.maxCorrectionSteps ∧
        method.acceptedTrial k =
          Nat.iterate
            (method.correctionMapAt k)
            (method.correctionCount k)
            (method.trialPointAt k) ∧
        (∀ j, j < method.correctionCount k →
          ¬ IsCorrectionAccepted
              method.objective
              method.constraint
              method.correctionTolerance
              (method.iterate k)
              (Nat.iterate
                (method.correctionMapAt k)
                j
                (method.trialPointAt k))) ∧
        IsCorrectionAccepted
          method.objective
          method.constraint
          method.correctionTolerance
          (method.iterate k)
          (method.acceptedTrial k) :=
  Iff.rfl

/-- For `k ≥ 1` with stage `k + 1` active, the accepted point is the iterate obtained by
applying the stage correction map to the trial point the recorded number of times. -/
theorem acceptedTrial_eq_iterate_correctionMapAt
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    method.acceptedTrial k =
      Nat.iterate
        (method.correctionMapAt k)
        (method.correctionCount k)
        (method.trialPointAt k) := by
  exact (method.acceptedTrial_spec_iff k).mp (method.acceptedTrial_isAccepted hk hactive) |>.2.2.1

/-- For `k ≥ 1` with stage `k + 1` active, every correction iterate before the recorded
count fails the acceptance test. -/
theorem earlierCorrectionIterate_notAccepted
    (method : Run ambientDim constraintDim tangentDim)
    {k j : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1))
    (hj : j < method.correctionCount k) :
    ¬ IsCorrectionAccepted
        method.objective
        method.constraint
        method.correctionTolerance
        (method.iterate k)
        (Nat.iterate (method.correctionMapAt k) j (method.trialPointAt k)) := by
  exact
    ((method.acceptedTrial_spec_iff k).mp
      (method.acceptedTrial_isAccepted hk hactive) |>.2.2.2.1) j hj

/-- For `k ≥ 1` with stage `k + 1` active, the accepted point satisfies the constraint
residual bound and strictly decreases the objective relative to `x_k`. -/
theorem acceptedTrial_correctionAccepted
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    IsCorrectionAccepted
      method.objective
      method.constraint
      method.correctionTolerance
      (method.iterate k)
      (method.acceptedTrial k) := by
  exact (method.acceptedTrial_spec_iff k).mp (method.acceptedTrial_isAccepted hk hactive) |>.2.2.2.2

/-- For `k ≥ 1` with stage `k + 1` active, the next iterate equals the accepted trial point. -/
theorem iterate_succ_eq_acceptedTrial
    (method : Run ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active (k + 1)) :
    method.iterate (k + 1) = method.acceptedTrial k :=
  method.iterate_succ k hk hactive

end Run

end EqualityConstrained.ProjectedGradient
