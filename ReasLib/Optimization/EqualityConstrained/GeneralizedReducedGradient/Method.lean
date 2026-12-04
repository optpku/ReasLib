module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Trial
public import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Run
import Mathlib.Tactic.NormNum

/-!
# The generalized reduced-gradient method

On a split space, the method moves the nonbasic variables along the
negative reduced gradient and uses a bounded correction loop for the
basic variables. Backtracking selects a positive step whose corrected
trial point meets the constraint residual tolerance and strictly
decreases the objective. The module records the stopping test on the
reduced-gradient norm and provides run structures that retain the
stage data or the accepted steps for subsequent analysis.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

variable {basicDim nonbasicDim : ℕ}

/-- A generalized reduced-gradient method on a split space records a feasible initial point `x₁
∈ X`, tolerances `ε ≥ 0` and `ε̄ > 0`, a positive integer correction bound `M`, and stagewise
data `x_k`, `A_B`, `A_N`, `λ_k`, `g̃_k`, `α_k⁽⁰⁾`, the accepted backtracking count, and the
accepted correction count. The nonbasic trial, the basic correction loop, and the accepted split
trial point are determined by the stage data. Linearization is required at active positive
stages, and a positive stage continues exactly when it is active and `ε < ‖g̃_k‖`. Acceptance
data are required at continuing positive stages. -/
structure GeneralizedReducedGradientMethod where
  feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ
  constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
    EuclideanSpace ℝ (Fin basicDim)
  ε : ℝ
  εBar : ℝ
  maxCorrections : ℕ
  initialPoint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  active : ℕ → Prop
  iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ
  nonbasicJacobian : ℕ → Matrix (Fin nonbasicDim) (Fin basicDim) ℝ
  multiplier : ℕ → EuclideanSpace ℝ (Fin basicDim)
  reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim)
  initialStepSize : ℕ → ℝ
  acceptedBacktrack : ℕ → ℕ
  acceptedCorrection : ℕ → ℕ
  epsilon_nonneg : 0 ≤ ε
  epsilonBar_pos : 0 < εBar
  maxCorrections_pos : 0 < maxCorrections
  initialPoint_mem : initialPoint ∈ feasibleSet
  active_one : active 1
  iterate_one_eq : iterate 1 = initialPoint
  iterate_mem_feasibleSet :
    ∀ k, 1 ≤ k → active k → iterate k ∈ feasibleSet
  basicJacobian_nonsingular :
    ∀ k, 1 ≤ k → active k → IsUnit (Matrix.det (basicJacobian k))
  stepTwoSpec :
    ∀ k, 1 ≤ k → active k →
      GeneralizedReducedGradientStepTwoSpec
        objective
        constraint
        (iterate k)
        (basicJacobian k)
        (nonbasicJacobian k)
        (multiplier k)
        (reducedGradient k)
  active_succ_iff :
    ∀ k, (1 ≤ k → active (k + 1)) ↔ active k ∧ ε < ‖reducedGradient k‖
  initialStepSize_pos :
    ∀ k, 1 ≤ k → active (k + 1) → 0 < initialStepSize k
  earlierBacktrackingRejected :
    ∀ k, 1 ≤ k → active (k + 1) →
      ∀ l, l < acceptedBacktrack k →
        GeneralizedReducedGradientEarlierBacktrackRejection
          objective
          iterate
          constraint
          εBar
          maxCorrections
          (generalizedReducedGradientStageTrialBasic
            constraint
            basicJacobian
            reducedGradient
            initialStepSize
            iterate)
          (generalizedReducedGradientStageTrialNonbasic
            iterate
            reducedGradient
            initialStepSize)
          k
          l
  acceptedCorrectionAt_eq_some :
    ∀ k, 1 ≤ k → active (k + 1) →
      generalizedReducedGradientStageAcceptedCorrectionAt
          objective
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          εBar
          maxCorrections
          iterate
          k
          (acceptedBacktrack k) =
        some (acceptedCorrection k)
  iterate_succ_eq_acceptedTrialPoint :
    ∀ k, 1 ≤ k → active (k + 1) →
      iterate (k + 1) =
        generalizedReducedGradientStageTrialPoint
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          iterate
          k
          (acceptedBacktrack k)
          (acceptedCorrection k)

namespace GeneralizedReducedGradientMethod

/-- The nonbasic trial attached to stage `k` and backtracking count `l`. -/
def trialNonbasic
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k l : ℕ) : EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientStageTrialNonbasic
    method.iterate
    method.reducedGradient
    method.initialStepSize
    k
    l

/-- The basic correction iteration attached to stage `k` and backtracking count `l`. -/
def trialBasic
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k l : ℕ) : ℕ → EuclideanSpace ℝ (Fin basicDim) :=
  generalizedReducedGradientStageTrialBasic
    method.constraint
    method.basicJacobian
    method.reducedGradient
    method.initialStepSize
    method.iterate
    k
    l

/-- The split trial point attached to stage `k`, backtracking count `l`, and correction
count `j`. -/
def trialPoint
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k l j : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientStageTrialPoint
    method.constraint
    method.basicJacobian
    method.reducedGradient
    method.initialStepSize
    method.iterate
    k
    l
    j

/-- The residual search attached to stage `k` and a fixed backtracking count `l` returns the first
residual-acceptable correction count if one exists among `1, ..., M`. -/
def firstResidualAcceptedCorrection
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k l : ℕ) : Option ℕ :=
  generalizedReducedGradientStageFirstResidualAcceptedCorrection
    method.constraint
    method.εBar
    method.basicJacobian
    method.reducedGradient
    method.initialStepSize
    method.maxCorrections
    method.iterate
    k
    l

/-- The acceptance search attached to stage `k` and a fixed backtracking count `l`
returns the first residual-acceptable correction count when that first residual-acceptable
correction also decreases the objective; otherwise it returns `none`. -/
def acceptedCorrectionAt
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k l : ℕ) : Option ℕ :=
  generalizedReducedGradientStageAcceptedCorrectionAt
    method.objective
    method.constraint
    method.basicJacobian
    method.reducedGradient
    method.initialStepSize
    method.εBar
    method.maxCorrections
    method.iterate
    k
    l

/-- The accepted steplength at a continuing stage is the initial steplength `α_k⁽⁰⁾`
after the recorded number of halvings. -/
def acceptedTrialStepSize
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k : ℕ) : ℝ :=
  generalizedReducedGradientTrialStepSize
    (method.initialStepSize k)
    (method.acceptedBacktrack k)

/-- The accepted split trial point at a continuing stage is obtained from the accepted
backtracking count and accepted correction count recorded at that stage. -/
def acceptedTrialPoint
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  method.trialPoint
    k
    (method.acceptedBacktrack k)
    (method.acceptedCorrection k)

/-- The accepted correction count is exactly the value returned by
`method.acceptedCorrectionAt k (method.acceptedBacktrack k)`. -/
theorem acceptedCorrection_spec
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.acceptedCorrectionAt k (method.acceptedBacktrack k) =
      some (method.acceptedCorrection k) := by
  -- This is the stored Step 6/Step 7 acceptance datum for stage `k`.
  simpa [acceptedCorrectionAt] using method.acceptedCorrectionAt_eq_some k hk hnext

/-- The iterate sequence of the method, indexed by the outer stage. -/
def asFunction
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) :
      ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) :=
  method.iterate

/-- The iterate-function view at stage `k` equals the recorded iterate. -/
theorem asFunction_apply
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k : ℕ) :
    method.asFunction k = method.iterate k := by
  rfl

/-- The stage `k = 1` iterate of `method` is the initial point `x₁`. -/
theorem iterate_one
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) :
    method.iterate 1 = method.initialPoint := by
  -- Step 1 stores the initial iterate as the initial point.
  exact method.iterate_one_eq

/-- The stage `k = 1` iterate of `method` is feasible because it is the initial point
`x₁ ∈ X`. -/
theorem iterate_one_mem_feasibleSet
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) :
    method.iterate 1 ∈ method.feasibleSet := by
  -- The initial iterate is feasible because it is exactly the recorded initial point.
  simpa [method.iterate_one] using method.initialPoint_mem

/-- The method terminates at stage `k` when the stopping test
`‖g̃_k‖ ≤ ε` holds at `x_k`. -/
def terminatedAt
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k : ℕ) : Prop :=
  ‖method.reducedGradient k‖ ≤ method.ε

/-- Unfolding `method.terminatedAt k` gives the stopping test `‖g̃_k‖ ≤ ε`. -/
theorem terminatedAt_iff
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    (k : ℕ) :
    method.terminatedAt k ↔ ‖method.reducedGradient k‖ ≤ method.ε := by
  -- `terminatedAt` is defined by the Step 3 norm test.
  rfl

/-- For `1 ≤ k`, the successor stage is active exactly when stage `k` is active and fails the
stopping test. -/
theorem active_succ_iff_not_terminatedAt
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ} (hk : 1 ≤ k) :
    method.active (k + 1) ↔ method.active k ∧ ¬ method.terminatedAt k := by
  have hActiveSucc :
      (1 ≤ k → method.active (k + 1)) ↔
        method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
    simpa using method.active_succ_iff k
  constructor
  · -- Any active next stage yields the left side of the stored continuation equivalence.
    intro hnext
    have hContinue := hActiveSucc.mp (fun _ ↦ hnext)
    simpa [terminatedAt, not_le] using hContinue
  · -- Conversely, the stored continuation equivalence returns `active (k + 1)` once `hk` is fixed.
    intro hContinue
    have hContinue' : method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
      simpa [terminatedAt, not_le] using hContinue
    exact hActiveSucc.mpr hContinue' hk

/-- The accepted steplength at a continuing stage is positive. -/
theorem acceptedTrialStepSize_pos
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    0 < method.acceptedTrialStepSize k := by
  -- The accepted Step 6 steplength is the positive initial steplength divided by `2^l`.
  change
    0 <
      method.initialStepSize k / ((2 : ℝ) ^ method.acceptedBacktrack k)
  exact div_pos
    (method.initialStepSize_pos k hk hnext)
    (pow_pos (by norm_num) _)

/-- At a continuing stage, the accepted trial point satisfies the
residual test `‖c(x_B, x_N)‖ ≤ ε̄`. -/
theorem acceptedTrialPoint_residual_small
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    generalizedReducedGradientResidualAccepts
      method.constraint
      method.εBar
      method.trialBasic
      method.trialNonbasic
      k
      (method.acceptedBacktrack k)
      (method.acceptedCorrection k) := by
  -- Extract the Step 5 residual test from the accepted Step 6/Step 7 search result.
  have htests :=
    acceptedCorrectionAt_eq_some_implies_tests
      (objective := method.objective)
      (constraint := method.constraint)
      (basicJacobian := fun _ ↦ method.basicJacobian k)
      (reducedGradient := fun _ ↦ method.reducedGradient k)
      (initialStepSize := fun _ ↦ method.initialStepSize k)
      (εBar := method.εBar)
      (maxCorrections := method.maxCorrections)
      (x := method.iterate k)
      (l := method.acceptedBacktrack k)
      (j := method.acceptedCorrection k)
      (by
        simpa [acceptedCorrectionAt, generalizedReducedGradientStageAcceptedCorrectionAt] using
          method.acceptedCorrection_spec hk hnext)
  -- Reinterpret the extracted Step 5 fact through the stage-specific trial-point aliases.
  simpa [GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientResidualAccepts,
    generalizedReducedGradientResidualAcceptsAt, generalizedReducedGradientTrialPointAt,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize] using
    htests.1

/-- At a continuing stage, the accepted trial point strictly decreases the objective value. -/
theorem acceptedTrialPoint_objectiveDecrease
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    generalizedReducedGradientObjectiveAccepts
      method.objective
      method.iterate
      method.trialBasic
      method.trialNonbasic
      k
      (method.acceptedBacktrack k)
      (method.acceptedCorrection k) := by
  -- Extract the Step 7 objective-decrease test from the accepted Step 6/Step 7 search result.
  have htests :=
    acceptedCorrectionAt_eq_some_implies_tests
      (objective := method.objective)
      (constraint := method.constraint)
      (basicJacobian := fun _ ↦ method.basicJacobian k)
      (reducedGradient := fun _ ↦ method.reducedGradient k)
      (initialStepSize := fun _ ↦ method.initialStepSize k)
      (εBar := method.εBar)
      (maxCorrections := method.maxCorrections)
      (x := method.iterate k)
      (l := method.acceptedBacktrack k)
      (j := method.acceptedCorrection k)
      (by
        simpa [acceptedCorrectionAt, generalizedReducedGradientStageAcceptedCorrectionAt] using
          method.acceptedCorrection_spec hk hnext)
  -- Reinterpret the extracted Step 7 fact through the stage-specific trial-point aliases.
  simpa [GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientObjectiveAccepts,
    generalizedReducedGradientObjectiveAcceptsAt, generalizedReducedGradientTrialPointAt,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize] using
    htests.2

/-- At a continuing stage, the accepted trial point is feasible. -/
theorem acceptedTrialPoint_mem_feasibleSet
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.acceptedTrialPoint k ∈ method.feasibleSet := by
  -- The next iterate is feasible at every continuing stage.
  have hmem : method.iterate (k + 1) ∈ method.feasibleSet :=
    method.iterate_mem_feasibleSet (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hnext
  -- Step 7 records that this next iterate is exactly the accepted trial point.
  have hEq : method.iterate (k + 1) = method.acceptedTrialPoint k := by
    simpa [acceptedTrialPoint, trialPoint] using
      method.iterate_succ_eq_acceptedTrialPoint k hk hnext
  simpa [hEq] using hmem

/-- If the stopping test already holds at an active stage `k`, the algorithm does not
continue to stage `k + 1`. -/
theorem not_active_succ_of_terminatedAt
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (_hactive : method.active k)
    (hstop : method.terminatedAt k) :
    ¬ method.active (k + 1) := by
  -- A terminated active stage cannot satisfy the continuation criterion.
  intro hnext
  exact ((method.active_succ_iff_not_terminatedAt hk).1 hnext).2 hstop

/-- At a continuing positive stage `k`, the next iterate is the accepted trial point. -/
theorem iterate_succ_eq_acceptedTrialPoint_of_active
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.iterate (k + 1) = method.acceptedTrialPoint k := by
  -- The recorded next iterate is the accepted Step 4/Step 5 trial point.
  simpa [acceptedTrialPoint, trialPoint] using
    method.iterate_succ_eq_acceptedTrialPoint k hk hnext

/-- Forget the correction and backtracking search bookkeeping and retain the
convergence-relevant run data. -/
def toRun
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) : _root_.GeneralizedReducedGradientRun (basicDim := basicDim)
    (nonbasicDim := nonbasicDim) where
  feasibleSet := method.feasibleSet
  objective := method.objective
  constraint := method.constraint
  ε := method.ε
  active := method.active
  iterate := method.iterate
  basicJacobian := method.basicJacobian
  nonbasicJacobian := method.nonbasicJacobian
  multiplier := method.multiplier
  reducedGradient := method.reducedGradient
  initialStepSize := method.initialStepSize
  iterate_mem_feasibleSet := method.iterate_mem_feasibleSet
  basicJacobian_nonsingular := method.basicJacobian_nonsingular
  stepTwoSpec := method.stepTwoSpec
  active_succ_iff := method.active_succ_iff

/-- Forget the correction and backtracking search bookkeeping and retain only the accepted point
and accepted steplength attached to each continuing stage, together with the residual test and
objective-decrease facts that justify those accepted objects. -/
def toAcceptedStepRun
    (method : _root_.GeneralizedReducedGradientMethod (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) :
      _root_.GeneralizedReducedGradientAcceptedStepRun (basicDim := basicDim)
    (nonbasicDim := nonbasicDim) where
  toGeneralizedReducedGradientRun := method.toRun
  εBar := method.εBar
  acceptedTrialPoint := method.acceptedTrialPoint
  acceptedTrialStepSize := method.acceptedTrialStepSize
  epsilonBar_pos := method.epsilonBar_pos
  acceptedTrialStepSize_pos := fun k hk hnext ↦ by
    simpa [toRun] using method.acceptedTrialStepSize_pos hk hnext
  acceptedTrialPoint_residual_small := fun k hk hnext ↦ by
    simpa [toRun, GeneralizedReducedGradientMethod.acceptedTrialPoint,
      GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
      GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientResidualAccepts,
      generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
      generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic] using
      method.acceptedTrialPoint_residual_small hk hnext
  acceptedTrialPoint_objectiveDecrease := fun k hk hnext ↦ by
    simpa [toRun, GeneralizedReducedGradientMethod.acceptedTrialPoint,
      GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
      GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientObjectiveAccepts,
      generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
      generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic] using
      method.acceptedTrialPoint_objectiveDecrease hk hnext
  iterate_succ_eq_acceptedTrialPoint := fun k hk hnext ↦ by
    simpa [toRun] using method.iterate_succ_eq_acceptedTrialPoint_of_active hk hnext

end GeneralizedReducedGradientMethod
