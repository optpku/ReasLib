/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.GeneralizedElimination
public import ReasLib.Optimization.LineSearch.FeasibleStep

/-!
# Runs of generalized elimination

A one-based run records the elimination graphs, nonbasic coordinates,
multipliers, directions, and step sizes. At each active stage the graph
lifts the nonbasic coordinate to a feasible point, and the reduced
gradient equals the nonbasic part of the Lagrangian stationarity
residual. The run continues when its reduced-gradient norm exceeds the
tolerance. A continuing stage takes a feasible reduced descent direction,
uses exact line search over positive feasible parameters, and lifts the
resulting trial point to obtain the successor iterate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

open scoped Gradient

namespace EqualityConstrained

variable {n m : ℕ}

/-- A one-based generalized elimination run with fixed objective `f`, equality constraint
`c`, feasible set `X`, and nonnegative tolerance `ε`. It records the initial graph,
nonbasic coordinate and multiplier, and the stagewise graphs `M_k`, coordinates `(w_k)_N`,
multipliers `λ_k`, directions `d̄_k`, and step sizes `α_k`.
At every positive active stage the graph point and multiplier satisfy the stage validity
conditions. For `k ≥ 1`, the successor is active exactly when stage `k` is active and
`ε < ‖ḡ_k‖`. When the successor is active, the direction gives feasible reduced
descent, the step size minimizes the reduced objective over positive feasible
parameters, and the next ambient iterate equals the current graph's lift of
`(w_k)_N + α_k d̄_k`. -/
structure GeneralizedEliminationRun (n m : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  constraint : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  feasibleSet : Set (EuclideanSpace ℝ (Fin n))
  tolerance : ℝ
  initialElimination : GeneralizedEliminationMethod n m
  initialReducedVariable : EuclideanSpace ℝ (Fin (n - m))
  initialMultiplier : EuclideanSpace ℝ (Fin m)
  active : ℕ → Prop
  elimination : ℕ → GeneralizedEliminationMethod n m
  reducedVariable : ℕ → EuclideanSpace ℝ (Fin (n - m))
  multiplier : ℕ → EuclideanSpace ℝ (Fin m)
  direction : ℕ → EuclideanSpace ℝ (Fin (n - m))
  stepSize : ℕ → ℝ
  tolerance_nonneg : 0 ≤ tolerance
  active_one : active 1
  elimination_one : elimination 1 = initialElimination
  reducedVariable_one : reducedVariable 1 = initialReducedVariable
  multiplier_one : multiplier 1 = initialMultiplier
  /-- Every feasible point `x ∈ X` satisfies the equality constraint equation `c x = 0`. -/
  feasibleSet_constraint_eq_zero :
    ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ feasibleSet → constraint x = 0
  elimination_constraint :
    ∀ k, 1 ≤ k → active k → (elimination k).constraint = constraint
  stage_spec :
    ∀ k, 1 ≤ k → active k →
      GeneralizedEliminationStageValid
        objective
        feasibleSet
        (elimination k)
        (reducedVariable k)
        (multiplier k)
  active_succ_iff (k : ℕ) (hk : 1 ≤ k) :
    active (k + 1) ↔
      active k ∧
        tolerance <
          ‖(elimination k).reducedGradient objective (reducedVariable k)‖
  direction_spec :
    ∀ k, 1 ≤ k → active (k + 1) →
      LineSearch.IsFeasibleGradientDescent
        ((elimination k).reducedObjective objective)
        (reducedVariable k)
        ((elimination k).reducedFeasibleSet feasibleSet)
        (direction k)
  stepSize_spec :
    ∀ k, 1 ≤ k → active (k + 1) →
      LineSearch.IsFeasibleExactStep
        ((elimination k).reducedObjective objective)
        ((elimination k).reducedFeasibleSet feasibleSet)
        (reducedVariable k)
        (direction k)
        (stepSize k)
  iterate_succ_eq_trialPoint_spec :
    ∀ k, 1 ≤ k → active (k + 1) →
      (elimination (k + 1)).graphPoint (reducedVariable (k + 1)) =
        (elimination k).graphPoint
          (reducedVariable k + stepSize k • direction k)

namespace GeneralizedEliminationRun

/-- The current ambient iterate
`x_k = S_B φ̄_k ((w_k)_N) + S_N (w_k)_N`. -/
def iterate (run : GeneralizedEliminationRun n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (run.elimination k).graphPoint (run.reducedVariable k)

/-- The ambient iterate sequence `k ↦ x_k` of the run. -/
def iterateSequence (run : GeneralizedEliminationRun n m) : ℕ → EuclideanSpace ℝ (Fin n) :=
  run.iterate

/-- Evaluating the ambient iterate sequence at `k` gives the graph lift `run.iterate k`. -/
theorem iterateSequence_apply (run : GeneralizedEliminationRun n m) (k : ℕ) :
    run.iterateSequence k = run.iterate k :=
  rfl

/-- The iterate at stage `k` is the elimination-graph point at its nonbasic coordinate. -/
theorem iterate_eq
    (run : GeneralizedEliminationRun n m) (k : ℕ) :
    run.iterate k = (run.elimination k).graphPoint (run.reducedVariable k) :=
  rfl

/-- The initial ambient point `x₁`, given by the initial graph at the initial nonbasic coordinate. -/
def initialPoint (run : GeneralizedEliminationRun n m) :
    EuclideanSpace ℝ (Fin n) :=
  run.initialElimination.graphPoint run.initialReducedVariable

/-- The gradient `ḡ_k` of the objective reduced along `M_k`, evaluated at `(w_k)_N`. -/
abbrev currentReducedGradient
    (run : GeneralizedEliminationRun n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin (n - m)) :=
  (run.elimination k).reducedGradient run.objective (run.reducedVariable k)

/-- The continuing-stage nonbasic update `(w_k)_N + α_k d̄_k`. -/
def nextReducedVariable
    (run : GeneralizedEliminationRun n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin (n - m)) :=
  run.reducedVariable k + run.stepSize k • run.direction k

/-- The ambient trial point
`S_B φ̄_k ((w_k)_N + α_k d̄_k) + S_N ((w_k)_N + α_k d̄_k)`. -/
def trialPoint
    (run : GeneralizedEliminationRun n m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (run.elimination k).graphPoint (run.nextReducedVariable k)

/-- The current reduced feasible set on nonbasic variables induced by `X` and `M_k`. -/
abbrev stageReducedFeasibleSet
    (run : GeneralizedEliminationRun n m) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin (n - m))) :=
  (run.elimination k).reducedFeasibleSet run.feasibleSet

/-- The positive reduced-feasible line-search domain attached to the current stage data
`((w_k)_N, d̄_k)`. -/
abbrev stageLineSearchDomain
    (run : GeneralizedEliminationRun n m) (k : ℕ) : Set ℝ :=
  LineSearch.positiveFeasibleSteps
    (run.reducedVariable k)
    (run.direction k)
    (run.stageReducedFeasibleSet k)

/-- The recorded step at stage `k` is exact and feasible for the reduced objective along the
recorded direction from the current nonbasic coordinate. -/
abbrev stageExactLineSearch
    (run : GeneralizedEliminationRun n m) (k : ℕ) : Prop :=
  LineSearch.IsFeasibleExactStep
    ((run.elimination k).reducedObjective run.objective)
    (run.stageReducedFeasibleSet k)
    (run.reducedVariable k)
    (run.direction k)
    (run.stepSize k)

/-- At an active stage `k ≥ 1`, the stage graph, nonbasic coordinate, and multiplier satisfy
the graph-point feasibility, differentiability, nonsingularity, and multiplier conditions. -/
theorem stage_valid
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active k) :
    GeneralizedEliminationStageValid
      run.objective
      run.feasibleSet
      (run.elimination k)
      (run.reducedVariable k)
      (run.multiplier k) :=
  run.stage_spec k hk hactive

/-- The ambient iterate at an active stage `k ≥ 1` belongs to the feasible set. -/
theorem stage_mem_feasibleSet
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active k) :
    run.iterate k ∈ run.feasibleSet :=
  (run.stage_valid hk hactive).mem_feasibleSet

/-- At an active stage `k ≥ 1`, the ambient constraint vanishes at the point reconstructed
from `wB` and `wN` exactly when `wB` is the basic coordinate selected by the stage graph. -/
theorem constraint_eq_zero_iff_eq_elimination
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active k)
    (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    run.constraint ((run.elimination k).point wB wN) = 0 ↔
      wB = (run.elimination k).phiBar wN :=
  by
    rw [← run.elimination_constraint k hk hactive]
    exact (run.elimination k).constraint_eq_zero_iff_eq_phiBar wB wN

/-- Any feasible point of `run` satisfies the equality constraint equation `constraint x = 0`.
-/
theorem constraint_eq_zero_of_mem_feasibleSet
    (run : GeneralizedEliminationRun n m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ run.feasibleSet) :
    run.constraint x = 0 :=
  run.feasibleSet_constraint_eq_zero hx

/-- For every active stage `k ≥ 1`, the current iterate `x_k` satisfies the equality constraint
equation. -/
theorem constraint_iterate_eq_zero
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active k) :
    run.constraint (run.iterate k) = 0 :=
  run.constraint_eq_zero_of_mem_feasibleSet (run.stage_mem_feasibleSet hk hactive)

/-- At each active stage `k ≥ 1`, the recorded multiplier satisfies the stage
generalized-elimination multiplier equation. -/
theorem multiplierEquation_of_active
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active k) :
    (run.elimination k).multiplierEquation
      run.objective
      (run.reducedVariable k)
      (run.multiplier k) :=
  (run.stage_valid hk hactive).multiplierEquation

/-- At an active stage `k ≥ 1`, the reduced gradient is the nonbasic stationarity
residual `S_Nᵀ (∇f(x_k) - J_c(x_k)ᵀ λ_k)` for the fixed ambient constraint `c`. -/
theorem currentReducedGradient_eq_nonbasicResidual
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active k) :
    run.currentReducedGradient k =
      Matrix.toEuclideanLin
        ((run.elimination k).nonbasicBlock.transpose :
          Matrix (Fin (n - m)) (Fin n) ℝ)
        (gradient run.objective (run.iterate k) -
          Matrix.toEuclideanLin
            ((constraintJacobian
                run.constraint
                (run.iterate k)).transpose :
              Matrix (Fin n) (Fin m) ℝ)
            (run.multiplier k)) := by
  let hstage := run.stage_valid hk hactive
  let hconstraint := run.elimination_constraint k hk hactive
  simpa only [iterate, hconstraint] using
    (run.elimination k).reducedGradient_eq_nonbasicStationarityResidual
      run.objective
      (run.reducedVariable k)
      (run.multiplier k)
      hstage.phiBar_differentiable
      hstage.objective_differentiable
      hstage.constraint_differentiable
      hstage.basicConstraintBlock_nonsingular
      hstage.multiplierEquation

/-- The stopping test at stage `k` holds when the reduced-gradient norm is at most the tolerance. -/
def terminatedAt
    (run : GeneralizedEliminationRun n m) (k : ℕ) : Prop :=
  ‖run.currentReducedGradient k‖ ≤ run.tolerance

/-- The stage `k` stopping test is equivalent to the inequality `‖ḡ_k‖ ≤ ε`. -/
theorem terminatedAt_iff
    (run : GeneralizedEliminationRun n m) (k : ℕ) :
    run.terminatedAt k ↔
      ‖run.currentReducedGradient k‖ ≤ run.tolerance :=
  Iff.rfl

/-- For `k ≥ 1`, stage `k + 1` is active exactly when stage `k` is active and its
reduced-gradient stopping test fails. -/
theorem active_succ_iff_not_terminatedAt
    (run : GeneralizedEliminationRun n m) {k : ℕ} (hk : 1 ≤ k) :
    run.active (k + 1) ↔ run.active k ∧ ¬ run.terminatedAt k := by
  have hActiveSucc := run.active_succ_iff k hk
  simpa [terminatedAt, not_le] using hActiveSucc

/-- For `k ≥ 1`, activity at stage `k + 1` implies activity at stage `k`. -/
theorem active_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    run.active k :=
  (run.active_succ_iff_not_terminatedAt hk).1 hactive |>.1

/-- For `k ≥ 1` with active successor, the step is exact and feasible along the current
generalized-elimination search ray. -/
theorem stepSize_spec_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    run.stageExactLineSearch k :=
  run.stepSize_spec k hk hactive

/-- For `k ≥ 1` with active successor, the recorded search direction is a feasible descent
direction for the current reduced objective on the reduced feasible set. -/
theorem direction_spec_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    LineSearch.IsFeasibleGradientDescent
      ((run.elimination k).reducedObjective run.objective)
      (run.reducedVariable k)
      (run.stageReducedFeasibleSet k)
      (run.direction k) :=
  run.direction_spec k hk hactive

/-- For `k ≥ 1` with active successor, the recorded direction has strictly negative inner
product with the reduced gradient. -/
theorem direction_descent_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    inner ℝ
        (run.direction k)
        (run.currentReducedGradient k) <
      0 :=
  (run.direction_spec_of_active_succ hk hactive).descent

/-- For `k ≥ 1` with active successor, the recorded step size is positive. -/
theorem stepSize_pos_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    0 < run.stepSize k :=
  LineSearch.IsFeasibleExactStep.pos (run.stepSize_spec_of_active_succ hk hactive)

/-- For `k ≥ 1` with active successor, the ambient trial point belongs to the feasible set `X`. -/
theorem trialPoint_mem_feasibleSet_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    run.trialPoint k ∈ run.feasibleSet :=
  ((run.elimination k).mem_reducedFeasibleSet_iff run.feasibleSet (run.nextReducedVariable k)).mp
    (LineSearch.IsFeasibleExactStep.add_smul_mem (run.stepSize_spec_of_active_succ hk hactive))

/-- For `k ≥ 1` with active successor, the fixed ambient constraint vanishes at the trial
point because it belongs to the feasible set. -/
theorem constraint_trialPoint_eq_zero_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    run.constraint
        (run.trialPoint k) =
      0 :=
  run.constraint_eq_zero_of_mem_feasibleSet
    (run.trialPoint_mem_feasibleSet_of_active_succ hk hactive)

/-- For `k ≥ 1` with active successor, the recorded step size minimizes the current reduced
objective along the search ray over all positive reduced-feasible parameters. -/
theorem stepSize_isMinOn_of_active_succ
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    IsMinOn
      (fun a : ℝ ↦
        (run.elimination k).reducedObjective
          run.objective
          (run.reducedVariable k + a • run.direction k))
      (run.stageLineSearchDomain k)
      (run.stepSize k) := by
  have hProfile :
      LineSearch.profile ((run.elimination k).reducedObjective run.objective)
          (run.reducedVariable k) (run.direction k) =
        (fun a : ℝ ↦
          (run.elimination k).reducedObjective run.objective
            (run.reducedVariable k + a • run.direction k)) :=
    funext (LineSearch.profile_apply ((run.elimination k).reducedObjective run.objective)
      (run.reducedVariable k) (run.direction k))
  simpa only [hProfile, stageLineSearchDomain] using
    (run.stepSize_spec_of_active_succ hk hactive).isMinOn

/-- For `k ≥ 1` with active successor, the next ambient iterate is the current graph lift
`x_(k + 1) = S_B φ̄_k ((w_k)_N + α_k d̄_k) + S_N ((w_k)_N + α_k d̄_k)`. -/
theorem iterate_succ_eq_trialPoint
    (run : GeneralizedEliminationRun n m)
    {k : ℕ} (hk : 1 ≤ k) (hactive : run.active (k + 1)) :
    run.iterate (k + 1) =
      run.trialPoint k := by
  simpa [iterate, trialPoint, nextReducedVariable] using
    run.iterate_succ_eq_trialPoint_spec k hk hactive

end GeneralizedEliminationRun

end EqualityConstrained
