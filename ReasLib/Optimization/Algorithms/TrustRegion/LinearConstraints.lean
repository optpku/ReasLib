/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Optimization.Constraints.LinearProblem

/-!
# Trust-region method with linear constraints

The subproblem minimizes a quadratic model over steps whose trial points
satisfy the linear constraints and whose coordinate infinity norms are at
most the radius. The trajectory stops when the Euclidean norm of the selected
step is within tolerance. At continuing stages, the ratio of actual to
predicted reduction controls acceptance and the radius update, and a supplied
relation governs the Hessian approximation.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

noncomputable section

variable {n me mi : ℕ}

/-- A trust-region state records the iterate `x_k`, the Hessian approximation `B_k`, and
the positive radius `Δ_k`. -/
structure LinearTrustRegionState (n : ℕ) where
  iterate : EuclideanSpace ℝ (Fin n)
  hessianApproximation : Matrix (Fin n) (Fin n) ℝ
  radius : ℝ
  radius_pos : 0 < radius

/-- A trust-region step `d` is feasible when the trial point `x_k + d` satisfies the problem's
linear constraints and the coordinate bound `‖d‖_∞ ≤ Δ_k` holds. -/
def LinearTrustRegion.feasibleSteps
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | state.iterate + d ∈ problem.feasibleSet ∧ EuclideanSpace.lInfNorm d ≤ state.radius}

/-- A step belongs to `LinearTrustRegion.feasibleSteps problem state` exactly when its trial point
is feasible and its coordinate ℓ∞ norm is at most the current trust-region radius. -/
theorem LinearTrustRegion.mem_feasibleSteps_iff
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ LinearTrustRegion.feasibleSteps problem state ↔
      state.iterate + d ∈ problem.feasibleSet ∧ EuclideanSpace.lInfNorm d ≤ state.radius :=
  Iff.rfl

/-- The quadratic trust-region model has constant term `f(x_k)`, linear term `g_kᵀ d`
for the supplied gradient, and quadratic term `(1/2) dᵀ B_k d` for the stored Hessian approximation. -/
def LinearTrustRegion.model
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (gradient : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun d ↦
    problem.objective state.iterate +
      dotProduct gradient.ofLp d.ofLp +
      (1 / 2 : ℝ) *
        dotProduct d.ofLp (WithLp.toLp 2 (state.hessianApproximation.mulVec d.ofLp)).ofLp

/-- A subproblem solution records the model gradient and a selected direction that globally
minimizes the quadratic model among feasible steps within the coordinate ℓ∞ radius. -/
structure LinearTrustRegionSubproblemSolution
    {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n) where
  modelGradient : EuclideanSpace ℝ (Fin n)
  direction : EuclideanSpace ℝ (Fin n)
  trialPoint_feasible : state.iterate + direction ∈ problem.feasibleSet
  radius_bound : EuclideanSpace.lInfNorm direction ≤ state.radius
  direction_minimizes :
    ∀ d : EuclideanSpace ℝ (Fin n),
      d ∈ LinearTrustRegion.feasibleSteps problem state →
        LinearTrustRegion.model problem state modelGradient direction ≤
          LinearTrustRegion.model problem state modelGradient d

namespace LinearTrustRegionSubproblemSolution

/-- The selected subproblem direction satisfies the trial-point constraints and the coordinate
ℓ∞ radius bound. -/
theorem direction_mem_stageFeasible
    {n me mi : ℕ}
    {problem : LinearTrustRegionProblem n me mi}
    {state : LinearTrustRegionState n}
    (subproblem : LinearTrustRegionSubproblemSolution problem state) :
    subproblem.direction ∈ LinearTrustRegion.feasibleSteps problem state :=
  ⟨subproblem.trialPoint_feasible, subproblem.radius_bound⟩

end LinearTrustRegionSubproblemSolution

/-- The actual reduction is the objective decrease from the current iterate `x_k` to the
trial point `x_k + d`. -/
def LinearTrustRegion.actualReduction
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (direction : EuclideanSpace ℝ (Fin n)) : ℝ :=
  problem.objective state.iterate - problem.objective (state.iterate + direction)

/-- The predicted reduction is the decrease of the quadratic model from the zero step to the
selected direction, evaluated with the same model gradient. -/
def LinearTrustRegion.predictedReduction
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (subproblem : LinearTrustRegionSubproblemSolution problem state) : ℝ :=
  LinearTrustRegion.model problem state subproblem.modelGradient 0 -
    LinearTrustRegion.model problem state subproblem.modelGradient subproblem.direction

/-- The acceptance ratio is the actual objective reduction divided by the predicted quadratic
model reduction for the selected direction. -/
def LinearTrustRegion.acceptanceRatio
    {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (subproblem : LinearTrustRegionSubproblemSolution problem state) : ℝ :=
  LinearTrustRegion.actualReduction problem state subproblem.direction /
    LinearTrustRegion.predictedReduction problem state subproblem

/-- The next iterate is `x_k + d_k` when the acceptance ratio is positive and `x_k` otherwise. -/
def LinearTrustRegion.nextIterate
    {n : ℕ}
    (state : LinearTrustRegionState n)
    (direction : EuclideanSpace ℝ (Fin n))
    (ratio : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if 0 < ratio then state.iterate + direction else state.iterate

/-- The next radius is half the current radius for ratios below `1/4`. For other ratios it
stays fixed when the ratio is below `3/4` or the coordinate ℓ∞ norm of the step is strictly below
the radius, and doubles otherwise. -/
def LinearTrustRegion.nextRadius
    {n : ℕ}
    (state : LinearTrustRegionState n)
    (direction : EuclideanSpace ℝ (Fin n))
    (ratio : ℝ) : ℝ :=
  if ratio < (1 / 4 : ℝ) then
    state.radius / 2
  else if ratio < (3 / 4 : ℝ) ∨ EuclideanSpace.lInfNorm direction < state.radius then
    state.radius
  else
    2 * state.radius

/-- A trace of a linearly constrained trust-region method starts at stage `1` at a feasible point
with a Hessian approximation, a positive radius, and a nonnegative tolerance. Each active stage
has a selected minimizer of the subproblem with an ℓ∞ trust-region bound. The stage stops
exactly when the Euclidean norm of that direction is at most the tolerance. A continuing
stage accepts the trial point exactly when the actual-to-predicted reduction ratio is positive,
updates the radius using the thresholds `1/4` and `3/4` and the ℓ∞ boundary test, and changes
the Hessian approximation according to the supplied update relation. -/
structure LinearTrustRegionMethod (n me mi : ℕ) where
  problem : LinearTrustRegionProblem n me mi
  tolerance : ℝ
  tolerance_nonneg : 0 ≤ tolerance
  initialState : LinearTrustRegionState n
  initialPoint_feasible : initialState.iterate ∈ problem.feasibleSet
  active : ℕ → Prop
  stageState : ℕ → LinearTrustRegionState n
  stageSubproblem :
    ∀ k : ℕ, LinearTrustRegionSubproblemSolution problem (stageState k)
  stageStops : ℕ → Prop
  stageStops_iff :
    ∀ k : ℕ, active k →
      stageStops k ↔ ‖(stageSubproblem k).direction‖ ≤ tolerance
  stageNextState :
    ∀ (k : ℕ) (_ : active k) (_ : ¬ stageStops k), LinearTrustRegionState n
  stageNextIterate_eq :
    ∀ (k : ℕ) (hk : active k) (hcontinue : ¬ stageStops k),
      (stageNextState k hk hcontinue).iterate =
        LinearTrustRegion.nextIterate
          (stageState k)
          (stageSubproblem k).direction
          (LinearTrustRegion.acceptanceRatio problem (stageState k) (stageSubproblem k))
  stageNextRadius_eq :
    ∀ (k : ℕ) (hk : active k) (hcontinue : ¬ stageStops k),
      (stageNextState k hk hcontinue).radius =
        LinearTrustRegion.nextRadius
          (stageState k)
          (stageSubproblem k).direction
          (LinearTrustRegion.acceptanceRatio problem (stageState k) (stageSubproblem k))
  hessianUpdateRule :
    ℕ →
      Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin n) ℝ →
          Prop
  active_one : active 1
  active_pos : ∀ k : ℕ, active k → 1 ≤ k
  stageState_one : stageState 1 = initialState
  feasible_stage :
    ∀ k : ℕ, active k → (stageState k).iterate ∈ problem.feasibleSet
  active_succ_iff :
    ∀ k : ℕ, 1 ≤ k → active (k + 1) ↔ active k ∧ ¬ stageStops k
  stageState_succ :
    ∀ (k : ℕ) (hk : active k) (hcontinue : ¬ stageStops k),
      stageState (k + 1) = stageNextState k hk hcontinue
  hessian_update_spec :
    ∀ (k : ℕ) (hk : active k) (hcontinue : ¬ stageStops k),
      hessianUpdateRule
        k
        (stageState k).hessianApproximation
        (stageNextState k hk hcontinue).hessianApproximation

namespace LinearTrustRegionMethod

/-- The explicit coercion value sends a linearly constrained trust-region trace to its underlying
optimization problem. -/
@[implicit_reducible]
def problemCoe :
    Coe (LinearTrustRegionMethod n me mi) (LinearTrustRegionProblem n me mi) where
  coe := LinearTrustRegionMethod.problem

/-- At every recorded stage, the selected subproblem direction satisfies the trial-point
constraints and the coordinate ℓ∞ radius bound. -/
theorem stageSubproblem_direction_mem_stageFeasible
    (method : LinearTrustRegionMethod n me mi) (k : ℕ) :
    (method.stageSubproblem k).direction ∈
      LinearTrustRegion.feasibleSteps method.problem (method.stageState k) :=
  (method.stageSubproblem k).direction_mem_stageFeasible

/-- At an active stage that has not stopped, the successor iterate is the point update
determined by the acceptance ratio and the selected direction. -/
theorem stageState_succ_iterate_eq
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    (method.stageState (k + 1)).iterate =
      LinearTrustRegion.nextIterate
        (method.stageState k)
        (method.stageSubproblem k).direction
        (LinearTrustRegion.acceptanceRatio
          method.problem
          (method.stageState k)
          (method.stageSubproblem k)) := by
  rw [method.stageState_succ k hk hcontinue, method.stageNextIterate_eq k hk hcontinue]

/-- At an active stage that has not stopped, the successor radius is determined by the
acceptance ratio and the coordinate ℓ∞ boundary test on the selected direction. -/
theorem stageState_succ_radius_eq
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    (method.stageState (k + 1)).radius =
      LinearTrustRegion.nextRadius
        (method.stageState k)
        (method.stageSubproblem k).direction
        (LinearTrustRegion.acceptanceRatio
          method.problem
          (method.stageState k)
          (method.stageSubproblem k)) := by
  rw [method.stageState_succ k hk hcontinue, method.stageNextRadius_eq k hk hcontinue]

/-- The iterate `x_k` stored in the trust-region state at stage `k`. -/
def iterate (method : LinearTrustRegionMethod n me mi) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (method.stageState k).iterate

/-- The direction `d_k` selected by the trust-region subproblem at stage `k`. -/
def direction (method : LinearTrustRegionMethod n me mi) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (method.stageSubproblem k).direction

/-- The trust-region radius `Δ_k` stored at stage `k`. -/
def radius (method : LinearTrustRegionMethod n me mi) (k : ℕ) : ℝ :=
  (method.stageState k).radius

/-- The Hessian approximation `B_k` stored at stage `k`. -/
def hessianApproximation (method : LinearTrustRegionMethod n me mi) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (method.stageState k).hessianApproximation

/-- The acceptance ratio `r_k` is the actual objective reduction divided by the predicted
model reduction for the direction selected at stage `k`. -/
def acceptanceRatio (method : LinearTrustRegionMethod n me mi) (k : ℕ) : ℝ :=
  LinearTrustRegion.acceptanceRatio method.problem (method.stageState k) (method.stageSubproblem k)

/-- The stage-1 iterate is the initial feasible point. -/
theorem iterate_one_eq
    (method : LinearTrustRegionMethod n me mi) :
    method.iterate 1 = method.initialState.iterate := by
  rw [iterate, method.stageState_one]

/-- The stage-1 trust-region radius is the initial radius. -/
theorem radius_one_eq
    (method : LinearTrustRegionMethod n me mi) :
    method.radius 1 = method.initialState.radius := by
  rw [radius, method.stageState_one]

/-- The stage-1 Hessian approximation is the initial Hessian approximation. -/
theorem hessianApproximation_one_eq
    (method : LinearTrustRegionMethod n me mi) :
    method.hessianApproximation 1 = method.initialState.hessianApproximation := by
  rw [hessianApproximation, method.stageState_one]

/-- At an active stage that has not stopped, the supplied Hessian update relation holds
between the current and successor Hessian approximations. -/
theorem hessianApproximation_succ_spec
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    method.hessianUpdateRule k (method.hessianApproximation k)
      (method.hessianApproximation (k + 1)) := by
  change
    method.hessianUpdateRule k (method.stageState k).hessianApproximation
      ((method.stageState (k + 1)).hessianApproximation)
  rw [method.stageState_succ k hk hcontinue]
  exact method.hessian_update_spec k hk hcontinue

end LinearTrustRegionMethod

end
