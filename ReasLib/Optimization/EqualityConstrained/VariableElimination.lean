/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Function.Defs
public import ReasLib.Optimization.EqualityConstrained.ReducedGradient
public import ReasLib.Optimization.LineSearch.FeasibleStep

/-!
# Variable elimination for equality constraints

An elimination map `φ` represents the zeros of the constraint as the graph
`x_B = φ x_N`. This graph defines a reduced feasible set and objective in
the nonbasic variables. At an active stage the basic Jacobian determines a
multiplier, and the nonbasic stationarity residual agrees with the reduced
gradient. If its norm exceeds the tolerance, the method takes an exact
feasible line-search step in the reduced space and lifts the result back to
the graph.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 11.2.
-/

@[expose] public section

noncomputable section

variable {basicDim nonbasicDim : ℕ}

/-- The point on the elimination graph over `x_N`, namely `(φ x_N, x_N)`. -/
def EqualityConstrained.VariableElimination.graphPoint
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  Function.prod φ id xN

/-- The basic component of the graph point over `xN` is `φ xN`. -/
@[simp] theorem EqualityConstrained.VariableElimination.graphPoint_fst
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    (EqualityConstrained.VariableElimination.graphPoint φ xN).1 = φ xN :=
  rfl

/-- The nonbasic component of the graph point over `xN` is `xN`. -/
@[simp] theorem EqualityConstrained.VariableElimination.graphPoint_snd
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    (EqualityConstrained.VariableElimination.graphPoint φ xN).2 = xN :=
  rfl

/-- The variable-elimination update lifts the affine trial point `xN + α • dBar` to
`(φ (xN + α • dBar), xN + α • dBar)` on the elimination graph. -/
def variableEliminationUpdate
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  EqualityConstrained.VariableElimination.graphPoint φ (xN + α • dBar)

/-- The basic component of `variableEliminationUpdate φ xN dBar α` is
`φ (xN + α • d̄)`. -/
@[simp] theorem EqualityConstrained.VariableElimination.update_fst
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ) :
    (variableEliminationUpdate φ xN dBar α).1 = φ (xN + α • dBar) :=
  rfl

/-- The nonbasic component of `variableEliminationUpdate φ xN dBar α` is
`x_N + α • d̄`. -/
@[simp] theorem EqualityConstrained.VariableElimination.update_snd
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ) :
    (variableEliminationUpdate φ xN dBar α).2 = xN + α • dBar :=
  rfl

/-- The reduced feasible set attached to `feasibleSet` and the elimination map `φ` consists of
those nonbasic points `x_N` whose lifted split point `(φ x_N, x_N)` lies in `feasibleSet`. -/
def variableEliminationReducedFeasibleSet
    (feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim)) :
    Set (EuclideanSpace ℝ (Fin nonbasicDim)) :=
  EqualityConstrained.VariableElimination.graphPoint φ ⁻¹' feasibleSet

/-- Membership in `variableEliminationReducedFeasibleSet feasibleSet φ` means that the split point
`(φ x_N, x_N)` is feasible. -/
@[simp] theorem EqualityConstrained.VariableElimination.mem_reducedFeasibleSet_iff
    (feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    xN ∈ variableEliminationReducedFeasibleSet feasibleSet φ ↔ (φ xN, xN) ∈ feasibleSet :=
  Iff.rfl

/-- The reduced objective attached to `objective` and the elimination map `φ` is
`x_N ↦ objective (φ x_N, x_N)`. -/
def variableEliminationReducedObjective
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim)) :
    EuclideanSpace ℝ (Fin nonbasicDim) → ℝ :=
  EqualityConstrained.reducedObjective (fun xB xN ↦ objective (xB, xN)) φ

/-- Unfolding `variableEliminationReducedObjective objective φ` gives the reduced objective value
at the split point `(φ x_N, x_N)`. -/
@[simp] theorem EqualityConstrained.VariableElimination.reducedObjective_eq
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    variableEliminationReducedObjective objective φ xN =
      objective (φ xN, xN) :=
  EqualityConstrained.reducedObjective_eq (fun xB xN ↦ objective (xB, xN)) φ xN

/-- The positive step sizes on the ray `xN + α • dBar` whose trial points lie in the
reduced feasible set. -/
abbrev variableEliminationLineSearchDomain
    (feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) : Set ℝ :=
  LineSearch.positiveFeasibleSteps
    xN
    dBar
    (variableEliminationReducedFeasibleSet feasibleSet φ)

/-- The reduced line-search domain consists of the positive parameters whose trial points
are reduced-feasible. -/
@[simp] theorem EqualityConstrained.VariableElimination.mem_lineSearchDomain_iff
    (feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ) :
    α ∈ variableEliminationLineSearchDomain feasibleSet φ xN dBar ↔
      0 < α ∧ xN + α • dBar ∈ variableEliminationReducedFeasibleSet feasibleSet φ :=
  LineSearch.mem_positiveFeasibleSteps_iff
    xN
    dBar
    (variableEliminationReducedFeasibleSet feasibleSet φ)
    α

/-- An exact reduced-space step follows a feasible direction, takes a positive feasible
parameter, and minimizes the objective along the lifted ray over all such parameters. -/
theorem EqualityConstrained.VariableElimination.exactLineSearch_iff
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ) :
    LineSearch.IsFeasibleExactStep
        (variableEliminationReducedObjective objective φ)
        (variableEliminationReducedFeasibleSet feasibleSet φ)
        xN
        dBar
        α ↔
      IsFeasibleDirectionAt
          (variableEliminationReducedFeasibleSet feasibleSet φ)
          xN
          dBar ∧
        α ∈ variableEliminationLineSearchDomain feasibleSet φ xN dBar ∧
          IsMinOn
            (fun a : ℝ ↦ objective (φ (xN + a • dBar), xN + a • dBar))
            (variableEliminationLineSearchDomain feasibleSet φ xN dBar)
            α :=
  LineSearch.isFeasibleExactStep_iff
    (variableEliminationReducedObjective objective φ)
    (variableEliminationReducedFeasibleSet feasibleSet φ)
    xN dBar α

/-- At a split point `x`, `AB` and `AN` are the transposed constraint Jacobian blocks.
The multiplier `lam` solves the basic partial-gradient equation, and `gTilde` is the nonbasic
partial gradient minus the action of `AN` on `lam`. -/
def EqualityConstrained.VariableElimination.linearizationSpec
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) →
      EuclideanSpace ℝ (Fin basicDim))
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : EuclideanSpace ℝ (Fin basicDim)) (gTilde : EuclideanSpace ℝ (Fin nonbasicDim)) :
    Prop :=
  AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
    AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
    partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
      Matrix.toEuclideanLin AB lam ∧
    gTilde =
      partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
        Matrix.toEuclideanLin AN lam

/-- The split linearization certificate is equivalent to the two transposed Jacobian
block equations, the basic multiplier equation, and the nonbasic reduced-gradient equation. -/
theorem EqualityConstrained.VariableElimination.linearizationSpec_iff
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) →
      EuclideanSpace ℝ (Fin basicDim))
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : EuclideanSpace ℝ (Fin basicDim)) (gTilde : EuclideanSpace ℝ (Fin nonbasicDim)) :
    EqualityConstrained.VariableElimination.linearizationSpec objective constraint x AB AN lam gTilde ↔
      AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
          Matrix.toEuclideanLin AB lam ∧
        gTilde =
          partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
            Matrix.toEuclideanLin AN lam :=
  Iff.rfl

/-- A variable-elimination run on the split space `x = (x_B, x_N)` with objective `f`,
equality constraint `c`, feasible set `X`, and elimination map `φ`. The equation `c(x) = 0`
holds exactly on the graph `x_B = φ x_N`. The run starts active at a feasible point `x₁ ∈ X`
with tolerance `ε ≥ 0`.

At each active stage `k ≥ 1`, the iterate is feasible and on the graph. The transposed basic
Jacobian block is nonsingular, the multiplier solves the basic partial-gradient equation, and
the nonbasic residual `g̃_k` equals the gradient of the reduced objective. The next stage is
active exactly when the current stage is active and `ε < ‖g̃_k‖`. Each continuing stage takes
an exact feasible line-search step along a feasible descent direction `d̄_k` and lifts the trial
point `(x_N)_k + α_k • d̄_k` to the graph. -/
structure VariableEliminationMethod where
  objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ
  constraint : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) →
    EuclideanSpace ℝ (Fin basicDim)
  feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim)
  ε : ℝ
  x1 : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)
  active : ℕ → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)
  basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ
  nonbasicJacobian : ℕ → Matrix (Fin nonbasicDim) (Fin basicDim) ℝ
  multiplier : ℕ → EuclideanSpace ℝ (Fin basicDim)
  reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim)
  direction : ℕ → EuclideanSpace ℝ (Fin nonbasicDim)
  stepSize : ℕ → ℝ
  constraint_eq_zero_iff_eq_phi
      (xB : EuclideanSpace ℝ (Fin basicDim)) (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    constraint (xB, xN) = 0 ↔ xB = φ xN
  epsilon_nonneg : 0 ≤ ε
  initialPoint_mem : x1 ∈ feasibleSet
  iterate_one : iterate 1 = x1
  active_one : active 1
  feasible (k : ℕ) (hk : 1 ≤ k) (hactive : active k) :
    iterate k ∈ feasibleSet
  iterate_compatible (k : ℕ) (hk : 1 ≤ k) (hactive : active k) :
    (iterate k).1 = φ (iterate k).2
  basicJacobian_nonsingular (k : ℕ) (hk : 1 ≤ k) (hactive : active k) :
    IsUnit (Matrix.det (basicJacobian k))
  stepTwoSpec (k : ℕ) (hk : 1 ≤ k) (hactive : active k) :
    EqualityConstrained.VariableElimination.linearizationSpec
      objective
      constraint
      (iterate k)
      (basicJacobian k)
      (nonbasicJacobian k)
      (multiplier k)
      (reducedGradient k)
  reducedGradient_eq_gradient (k : ℕ) (hk : 1 ≤ k) (hactive : active k) :
    reducedGradient k =
      gradient (variableEliminationReducedObjective objective φ) (iterate k).2
  active_succ_iff (k : ℕ) (hk : 1 ≤ k) :
    active (k + 1) ↔ active k ∧ ε < ‖reducedGradient k‖
  direction_spec (k : ℕ) (hk : 1 ≤ k) (hactive : active (k + 1)) :
    LineSearch.IsFeasibleGradientDescent
      (variableEliminationReducedObjective objective φ)
      (iterate k).2
      (variableEliminationReducedFeasibleSet feasibleSet φ)
      (direction k)
  stepSize_spec (k : ℕ) (hk : 1 ≤ k) (hactive : active (k + 1)) :
    LineSearch.IsFeasibleExactStep
      (variableEliminationReducedObjective objective φ)
      (variableEliminationReducedFeasibleSet feasibleSet φ)
      (iterate k).2
      (direction k)
      (stepSize k)
  iterate_succ (k : ℕ) (hk : 1 ≤ k) (hactive : active (k + 1)) :
    iterate (k + 1) =
      variableEliminationUpdate φ (iterate k).2 (direction k) (stepSize k)

namespace VariableEliminationMethod

/-- The sequence of iterates recorded by the variable elimination method. -/
def iterateSequence
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) :
    ℕ → EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  method.iterate

/-- Evaluating the iterate sequence at stage `k` gives the recorded iterate at that stage. -/
@[simp] theorem iterateSequence_apply
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (k : ℕ) :
    method.iterateSequence k = method.iterate k :=
  rfl

/-- The elimination-graph point of `method` over `x_N`. -/
def graphPoint
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  EqualityConstrained.VariableElimination.graphPoint method.φ xN

/-- Unfolding `method.graphPoint xN` gives `(method.φ xN, xN)`. -/
@[simp] theorem graphPoint_eq
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    method.graphPoint xN = (method.φ xN, xN) :=
  rfl

/-- The reduced feasible set determined by the elimination graph of `method`. -/
def reducedFeasibleSet
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) : Set (EuclideanSpace ℝ (Fin nonbasicDim)) :=
  variableEliminationReducedFeasibleSet method.feasibleSet method.φ

/-- Membership in `method.reducedFeasibleSet` means that the lifted graph point is feasible. -/
@[simp] theorem mem_reducedFeasibleSet_iff
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    xN ∈ method.reducedFeasibleSet ↔ method.graphPoint xN ∈ method.feasibleSet :=
  Iff.rfl

/-- The reduced objective induced by `method.objective` along the elimination graph. -/
def reducedObjective
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) : EuclideanSpace ℝ (Fin nonbasicDim) → ℝ :=
  variableEliminationReducedObjective method.objective method.φ

/-- Unfolding `method.reducedObjective xN` evaluates `method.objective` on the graph point. -/
@[simp] theorem reducedObjective_eq
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    method.reducedObjective xN = method.objective (method.graphPoint xN) :=
  rfl

/-- The positive step sizes whose trial points at `(xN, dBar)` lie in the run’s reduced
feasible set. -/
def lineSearchDomain
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) : Set ℝ :=
  LineSearch.positiveFeasibleSteps xN dBar method.reducedFeasibleSet

/-- Membership in `method.lineSearchDomain xN dBar` means positivity and reduced feasibility. -/
@[simp] theorem mem_lineSearchDomain_iff
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim))
    (α : ℝ) :
    α ∈ method.lineSearchDomain xN dBar ↔
      0 < α ∧ xN + α • dBar ∈ method.reducedFeasibleSet := by
  simp [VariableEliminationMethod.lineSearchDomain, VariableEliminationMethod.reducedFeasibleSet]

/-- The graph lift under `method.φ` of the affine trial point `xN + α • dBar`. -/
def update
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim))
    (α : ℝ) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  variableEliminationUpdate method.φ xN dBar α

/-- Unfolding `method.update xN dBar α` gives the graph point over `x_N + α • d̄`. -/
@[simp] theorem update_eq
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim))
    (α : ℝ) :
    method.update xN dBar α = method.graphPoint (xN + α • dBar) :=
  rfl

/-- The stopping test at stage `k` holds when the reduced gradient norm satisfies
`‖g̃_k‖ ≤ ε`. -/
def terminatedAt
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (k : ℕ) : Prop :=
  ‖method.reducedGradient k‖ ≤ method.ε

/-- The stopping test is equivalent to `‖g̃_k‖ ≤ ε`. -/
@[simp] theorem terminatedAt_iff
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (k : ℕ) :
    method.terminatedAt k ↔ ‖method.reducedGradient k‖ ≤ method.ε :=
  Iff.rfl

/-- For `k ≥ 1`, the successor stage is active exactly when stage `k` is active and
fails the stopping test. -/
theorem active_succ_iff_not_terminatedAt
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) :
    method.active (k + 1) ↔ method.active k ∧ ¬ method.terminatedAt k := by
  constructor
  · intro hSucc
    rcases (VariableEliminationMethod.active_succ_iff method k hk).1 hSucc with ⟨hActive, hNorm⟩
    refine ⟨hActive, ?_⟩
    simpa [VariableEliminationMethod.terminatedAt, not_le] using hNorm
  · rintro ⟨hActive, hNotTerminated⟩
    refine (VariableEliminationMethod.active_succ_iff method k hk).2 ⟨hActive, ?_⟩
    simpa [VariableEliminationMethod.terminatedAt, not_le] using hNotTerminated

/-- The equality-constraint equation `method.constraint (x_B, x_N) = 0` is solved exactly by the
elimination relation `x_B = method.φ x_N`. -/
theorem constraint_eq_zero_iff
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) (xB : EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    method.constraint (xB, xN) = 0 ↔ xB = method.φ xN :=
  method.constraint_eq_zero_iff_eq_phi xB xN

/-- Every graph point `(method.φ x_N, x_N)` of the elimination map satisfies the equality
constraints. -/
theorem constraint_graph_eq_zero
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) :
    method.constraint (method.φ xN, xN) = 0 :=
  (method.constraint_eq_zero_iff _ _).2 rfl

/-- At each active stage, the current iterate lies on the elimination graph
`x_B = method.φ x_N`. -/
theorem iterate_fst_eq_phi_of_active
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    (method.iterate k).1 = method.φ (method.iterate k).2 :=
  method.iterate_compatible k hk hactive

/-- At each active stage, the current iterate is exactly the graph point over its nonbasic
component. -/
theorem iterate_eq_graphPoint_of_active
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.iterate k = method.graphPoint (method.iterate k).2 := by
  ext <;>
    simp [VariableEliminationMethod.graphPoint,
      method.iterate_fst_eq_phi_of_active hk hactive]

/-- At each active stage, the current iterate satisfies the equality constraints defining the
elimination graph. -/
theorem constraint_iterate_eq_zero_of_active
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.constraint (method.iterate k) = 0 := by
  rw [method.iterate_eq_graphPoint_of_active hk hactive]
  exact method.constraint_graph_eq_zero (method.iterate k).2

/-- At every active stage `k ≥ 1`, the recorded transposed Jacobian blocks, multiplier,
and reduced gradient satisfy the split linearization equations. -/
theorem stepTwoSpec_of_active
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    EqualityConstrained.VariableElimination.linearizationSpec
      method.objective
      method.constraint
      (method.iterate k)
      (method.basicJacobian k)
      (method.nonbasicJacobian k)
      (method.multiplier k)
      (method.reducedGradient k) :=
  method.stepTwoSpec k hk hactive

/-- At each active stage, the recorded reduced gradient `g̃_k` agrees with the canonical
gradient of the reduced objective at `(x_N)_k`. -/
theorem reducedGradient_eq_of_active
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.reducedGradient k =
      gradient method.reducedObjective (method.iterate k).2 := by
  simpa [VariableEliminationMethod.reducedObjective] using
    method.reducedGradient_eq_gradient k hk hactive

/-- The initial iterate of `method` is feasible. -/
theorem iterate_one_mem_feasibleSet
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim)) :
    method.iterate 1 ∈ method.feasibleSet := by
  simpa [method.iterate_one] using method.initialPoint_mem

/-- On each continuing stage, the recorded search direction is a feasible descent direction for
the reduced objective on the reduced feasible set. -/
theorem direction_spec_of_active_succ
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    LineSearch.IsFeasibleGradientDescent
      method.reducedObjective
      (method.iterate k).2
      method.reducedFeasibleSet
      (method.direction k) := by
  simpa [VariableEliminationMethod.reducedObjective, VariableEliminationMethod.reducedFeasibleSet]
    using method.direction_spec k hk hactive

/-- On each continuing stage, the recorded direction and reduced gradient satisfy
`⟪d̄_k, g̃_k⟫ < 0`. -/
theorem direction_descent_of_active_succ
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    inner ℝ (method.direction k) (method.reducedGradient k) < 0 := by
  rw [method.reducedGradient_eq_of_active hk
    ((method.active_succ_iff_not_terminatedAt hk).1 hactive).1]
  simpa using
    LineSearch.IsFeasibleGradientDescent.descent (method.direction_spec_of_active_succ hk hactive)

/-- On each continuing stage, the recorded search direction is a descent direction for the
canonical reduced objective gradient. -/
theorem direction_gradient_descent_of_active_succ
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    inner ℝ (method.direction k) (gradient method.reducedObjective (method.iterate k).2) < 0 := by
  rw [← method.reducedGradient_eq_of_active hk
    ((method.active_succ_iff_not_terminatedAt hk).1 hactive).1]
  exact method.direction_descent_of_active_succ hk hactive

/-- On each continuing stage, the recorded step size minimizes the reduced objective
along the feasible ray over its positive feasible parameters. -/
theorem stepSize_spec_of_active_succ
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    LineSearch.IsFeasibleExactStep
      method.reducedObjective
      method.reducedFeasibleSet
      (method.iterate k).2
      (method.direction k)
      (method.stepSize k) := by
  simpa [VariableEliminationMethod.reducedObjective, VariableEliminationMethod.reducedFeasibleSet]
    using method.stepSize_spec k hk hactive

/-- On each continuing stage, the exact line-search step size is positive. -/
theorem stepSize_pos_of_active_succ
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    0 < method.stepSize k :=
  LineSearch.IsFeasibleExactStep.pos (method.stepSize_spec_of_active_succ hk hactive)

/-- On each continuing stage, the next iterate is the graph lift of the nonbasic
line-search trial point. -/
theorem iterate_succ_eq_update
    (method : VariableEliminationMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    method.iterate (k + 1) =
      method.update (method.iterate k).2 (method.direction k) (method.stepSize k) := by
  simpa [VariableEliminationMethod.update] using method.iterate_succ k hk hactive

end VariableEliminationMethod
