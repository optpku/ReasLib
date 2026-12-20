/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import ReasLib.Optimization.Constraints.LinearEquality
public import ReasLib.Optimization.EqualityConstrained.NullSpace

/-!
# Projected gradient for linear equality constraints

A run for `Aᵀ x = b` starts at a feasible point and uses a fixed full-column-rank
matrix `Z` with `Aᵀ Z = 0`. The search direction `-Z Zᵀ ∇f(x)` lies in the
constraint null space. A stage is active when this direction's norm exceeds
the tolerance, and the next iterate takes the recorded positive step
along it.
-/

@[expose] public section

noncomputable section

namespace EqualityConstrained.LinearProjectedGradient

/-- A one-based run of null-space projected gradient for `Aᵀ x = b` with a feasible starting
point, nonnegative tolerance, and a fixed matrix `Z` satisfying `Aᵀ Z = 0` and
`rank Z = n - m` for `m ≤ n`. The objective has a gradient at every stage `k ≥ 1`.
A stage is active exactly when the norm of `d_k = -Z Zᵀ ∇f(x_k)` exceeds the tolerance.
At each active stage the iterate is feasible and the next iterate is
`x_(k + 1) = x_k + α_k • d_k` for the recorded positive step `α_k`. -/
structure Run (n m : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  constraintMatrix : Matrix (Fin n) (Fin m) ℝ
  constraintTarget : EuclideanSpace ℝ (Fin m)
  nullMatrix : Matrix (Fin n) (Fin (n - m)) ℝ
  tolerance : ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  active : ℕ → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  hmn : m ≤ n
  tolerance_nonneg : 0 ≤ tolerance
  initialPoint_mem :
    initialPoint ∈ linearlyConstrainedFeasibleSet constraintMatrix constraintTarget
  nullMatrix_spec : constraintMatrix.transpose * nullMatrix = 0 ∧ Matrix.rank nullMatrix = n - m
  iterate_one : iterate 1 = initialPoint
  objective_hasGradientAt (k : ℕ) (_ : 1 ≤ k) :
    HasGradientAt objective (gradient objective (iterate k)) (iterate k)
  feasible (k : ℕ) (_ : 1 ≤ k) :
    active k → iterate k ∈ linearlyConstrainedFeasibleSet constraintMatrix constraintTarget
  active_iff (k : ℕ) (_ : 1 ≤ k) :
    active k ↔
      tolerance <
        ‖NullSpace.direction nullMatrix
            (NullSpace.reducedGradient nullMatrix
              (gradient objective (iterate k)))‖
  stepSize_pos (k : ℕ) (_ : 1 ≤ k) : active k → 0 < stepSize k
  iterate_succ (k : ℕ) (_ : 1 ≤ k) :
    active k →
      iterate (k + 1) =
        iterate k + stepSize k •
          NullSpace.direction nullMatrix
            (NullSpace.reducedGradient nullMatrix
              (gradient objective (iterate k)))

namespace Run

variable {n m : ℕ}

/-- The iterate sequence stored by the run. -/
def toIterates (method : Run n m) : ℕ → EuclideanSpace ℝ (Fin n) :=
  method.iterate

/-- Evaluating the stored iterate sequence at index `k` gives the recorded iterate `x_k`. -/
theorem toIterates_apply (method : Run n m) (k : ℕ) :
    method.toIterates k = method.iterate k := rfl

/-- The search direction `-Z Zᵀ ∇f(x_k)` at the recorded iterate `x_k`. -/
def directionAt (method : Run n m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  NullSpace.direction method.nullMatrix
    (NullSpace.reducedGradient method.nullMatrix
      (gradient method.objective (method.iterate k)))

/-- The direction at index `k` is the negative image under `Z` of the reduced gradient. -/
theorem directionAt_eq
    (method : Run n m) (k : ℕ) :
    method.directionAt k =
      NullSpace.direction method.nullMatrix
        (NullSpace.reducedGradient method.nullMatrix
          (gradient method.objective (method.iterate k))) := rfl

/-- The stagewise stopping criterion holds when the direction norm is at most the tolerance. -/
def terminatedAt (method : Run n m) (k : ℕ) : Prop :=
  ‖method.directionAt k‖ ≤ method.tolerance

/-- The stopping criterion at index `k` is equivalent to `‖d_k‖ ≤ ε`. -/
theorem terminatedAt_iff
    (method : Run n m) (k : ℕ) :
    method.terminatedAt k ↔ ‖method.directionAt k‖ ≤ method.tolerance := Iff.rfl

/-- The initial point of `method` is feasible for the equality constraints `Aᵀ x = b`. -/
theorem initialPoint_mem_feasibleSet
    (method : Run n m) :
    method.initialPoint ∈
      linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget :=
  method.initialPoint_mem

/-- The first iterate of `method` is the recorded feasible starting point `x₁`. -/
theorem iterate_one_eq_initialPoint
    (method : Run n m) :
    method.iterate 1 = method.initialPoint :=
  method.iterate_one

/-- The initial iterate of `method` is feasible for the equality constraints `Aᵀ x = b`. -/
theorem iterate_one_mem_feasibleSet
    (method : Run n m) :
    method.iterate 1 ∈
      linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget := by
  simpa [method.iterate_one_eq_initialPoint] using method.initialPoint_mem_feasibleSet

/-- A stage `k ≥ 1` is active exactly when the stopping criterion fails. -/
theorem active_iff_not_terminatedAt
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k) :
    method.active k ↔ ¬ method.terminatedAt k := by
  have hactive : method.active k ↔ method.tolerance < ‖method.directionAt k‖ := by
    simpa [directionAt] using (method.active_iff k hk)
  simpa [terminatedAt, not_le] using hactive

/-- If stage `k` is active, then the next iterate is obtained by moving along the
projected-gradient direction by the recorded positive step size `α_k`. -/
theorem iterate_succ_eq_add_direction
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active k) :
    method.iterate (k + 1) = method.iterate k + method.stepSize k • method.directionAt k := by
  simpa [directionAt] using method.iterate_succ k hk hactive

end Run

end EqualityConstrained.LinearProjectedGradient
