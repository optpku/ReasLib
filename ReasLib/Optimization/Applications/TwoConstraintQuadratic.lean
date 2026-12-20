/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.DualActiveSet.Step
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The dual method on a quadratic program with two inequalities

The objective is `‖x‖² / 2 - 3x₁ - x₂), subject to
`x₀ + x₁ + x₂ ≤ 1` and `x₁ - x₂ ≤ 1`. The dual active-set method
starts at the unconstrained minimizer `(0, 3, 1)` and adds one
constraint per full step, first reaching `(-1, 2, 0)` and then
`(-1, 3 / 2, 1 / 2)`.

The module verifies the search directions, step sizes, multiplier
updates, and stopping condition. An objective-gap identity proves
that the terminal point is the unique constrained minimizer.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.TwoConstraintQuadratic

open Matrix DualActiveSet

section

-- The public vector definitions reduce through these private coordinate conversions.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The canonical bridge from coordinate functions on `Fin 3` to points of `ℝ³`. -/
private abbrev point (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm x

/-- The canonical bridge from coordinate functions on `Fin 2` to multiplier vectors in `ℝ²`. -/
private abbrev multiplierPoint (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm x

/-- The Hessian matrix `I₃` of the three-variable quadratic objective. -/
def hessian : Matrix (Fin 3) (Fin 3) ℝ :=
  1

/-- The inverse Hessian `I₃` used in the dual-method initialization. -/
def inverseHessian : Matrix (Fin 3) (Fin 3) ℝ :=
  1

/-- The linear coefficient vector `(0, -3, -1)ᵀ` of the quadratic objective
`(1 / 2) x 0^2 + (1 / 2) x 1^2 + (1 / 2) x 2^2 - 3 * x 1 - x 2`. -/
def linearTerm : EuclideanSpace ℝ (Fin 3) :=
  point ![(0 : ℝ), -3, -1]

/-- The inequality matrix encoding
`-x 0 - x 1 - x 2 ≥ -1` and `x 2 - x 1 ≥ -1`. -/
def constraintMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  !![(-1 : ℝ), -1, -1; 0, -1, 1]

/-- The lower bound vector `(-1, -1)ᵀ` for the two inequality rows. -/
def constraintBound : EuclideanSpace ℝ (Fin 2) :=
  multiplierPoint ![(-1 : ℝ), -1]

/-- The three-variable identity-Hessian quadratic program with two inequality rows,
no equality constraints, and the identity as the two-sided Hessian inverse. -/
def problem : DualMethodProblem 3 2 where
  G := hessian
  hG_symm := by
    simp [hessian]
  Ginv := inverseHessian
  G_mul_Ginv := by
    simp [hessian, inverseHessian]
  Ginv_mul_G := by
    simp [hessian, inverseHessian]
  g := linearTerm
  Aeq := 0
  beq := 0
  Aineq := constraintMatrix
  bineq := constraintBound

/-- The objective is half the squared Euclidean norm minus `3 * x 1 + x 2`. -/
@[simp] theorem objective_apply (x : EuclideanSpace ℝ (Fin 3)) :
    problem.toQuadraticProgram.objective x =
      (1 / 2 : ℝ) * x 0 ^ (2 : ℕ) +
        (1 / 2 : ℝ) * x 1 ^ (2 : ℕ) +
        (1 / 2 : ℝ) * x 2 ^ (2 : ℕ) -
        3 * x 1 - x 2 := by
  rw [QuadraticProgram.objective_eq]
  simp [problem, hessian, linearTerm,
    point, dotProduct, Fin.sum_univ_three]
  ring_nf

/-- A point is feasible exactly when `-x 0 - x 1 - x 2 ≥ -1` and `x 2 - x 1 ≥ -1`. -/
@[simp] theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ problem.feasibleSet ↔
      -x 0 - x 1 - x 2 ≥ (-1 : ℝ) ∧ x 2 - x 1 ≥ (-1 : ℝ) := by
  rw [QuadraticProgram.mem_feasibleSet_iff]
  constructor
  · rintro ⟨_, hIneq⟩
    have hRow0 : x 0 + -1 + x 2 ≤ -x 1 := by
      simpa [problem, constraintMatrix,
        constraintBound, multiplierPoint, Fin.sum_univ_three,
        Fin.sum_univ_two, vecHead, vecTail] using hIneq 0
    have h0 : (-1 : ℝ) ≤ -x 0 - x 1 - x 2 := by
      linarith
    have h1 : (-1 : ℝ) ≤ x 2 - x 1 := by
      simpa [problem, constraintMatrix,
        constraintBound, multiplierPoint, Fin.sum_univ_three,
        Fin.sum_univ_two, vecHead, vecTail] using hIneq 1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨by ext i; exact Fin.elim0 i, ?_⟩
    intro i
    fin_cases i
    · simpa [problem, constraintMatrix,
        constraintBound, multiplierPoint, Fin.sum_univ_three,
        Fin.sum_univ_two, vecHead, vecTail] using (by linarith [h0] :
          x 0 + -1 + x 2 ≤ -x 1)
    · simpa [problem, constraintMatrix,
        constraintBound, multiplierPoint, Fin.sum_univ_three,
        Fin.sum_univ_two, vecHead, vecTail] using h1

/-- The unconstrained start point `x₁ = -G⁻¹ g = (0, 3, 1)ᵀ`. -/
def initialPoint : EuclideanSpace ℝ (Fin 3) :=
  point ![(0 : ℝ), 3, 1]

/-- The first full-step iterate `x₂ = (-1, 2, 0)ᵀ`. -/
def firstIterate : EuclideanSpace ℝ (Fin 3) :=
  point ![(-1 : ℝ), 2, 0]

/-- The second full-step iterate and constrained minimizer `(-1, 3 / 2, 1 / 2)ᵀ`. -/
def solution : EuclideanSpace ℝ (Fin 3) :=
  point ![(-1 : ℝ), 3 / 2, 1 / 2]

/-- The first dual-method search direction `d₁ = (-1, -1, -1)ᵀ`. -/
def firstDirection : EuclideanSpace ℝ (Fin 3) :=
  point ![(-1 : ℝ), -1, -1]

/-- The second dual-method search direction `d₂ = (0, -1, 1)ᵀ`. -/
def secondDirection : EuclideanSpace ℝ (Fin 3) :=
  point ![(0 : ℝ), -1, 1]

/-- The multiplier vector `barLambda₂ = (1, 0)ᵀ` after the first full step. -/
def firstMultiplier : EuclideanSpace ℝ (Fin 2) :=
  multiplierPoint ![(1 : ℝ), 0]

/-- The first full-step dual search `y₁ = A₁^* a₁ = 0` because the initial active-set inverse
vanishes. -/
def firstDualSearch : EuclideanSpace ℝ (Fin 2) :=
  0

/-- The multiplier vector `barLambda₃ = (1, 1 / 2)ᵀ` corresponding to the final iterate. -/
def finalMultiplier : EuclideanSpace ℝ (Fin 2) :=
  multiplierPoint ![(1 : ℝ), 1 / 2]

end

/-- The second dual search `y₂ = A₂^* a₂ = 0` has no positive working-set component. -/
def secondDualSearch : EuclideanSpace ℝ (Fin 2) :=
  0

/-- The first full-step size `α₁ = 1`. -/
def firstStepSize : ℝ :=
  1

/-- The second full-step size `α₂ = 1 / 2`. -/
def secondStepSize : ℝ :=
  1 / 2

/-- A full-size active-set inverse for the working set `{0}` after the first full step. -/
def firstAStar : Matrix (Fin 2) (Fin 3) ℝ :=
  !![(-1 / 3 : ℝ), -1 / 3, -1 / 3; 0, 0, 0]

/-- The projected inverse Hessian `Ĝ₂ = I - (1, 1, 1)ᵀ (1 / 3) (1, 1, 1)` after the first
constraint becomes active. -/
def firstHatG : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 / 3 : ℝ), -1 / 3, -1 / 3;
    -1 / 3, 2 / 3, -1 / 3;
    -1 / 3, -1 / 3, 2 / 3]

/-- A full-size active-set inverse for the working set `{0, 1}` at the final iterate. -/
def secondAStar : Matrix (Fin 2) (Fin 3) ℝ :=
  !![(-1 / 3 : ℝ), -1 / 3, -1 / 3;
    0, -1 / 2, 1 / 2]

/-- The projected inverse Hessian after both constraints are active at the final iterate. -/
def secondHatG : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 / 3 : ℝ), -1 / 3, -1 / 3;
    -1 / 3, 1 / 6, 1 / 6;
    -1 / 3, 1 / 6, 1 / 6]

/-- The stage at `(0, 3, 1)ᵀ` with objective `-5`, empty working set, zero multiplier,
identity projected inverse Hessian, and zero active-set inverse. -/
def initialStage : DualMethodState 3 2 where
  x := initialPoint
  objectiveValue := -5
  workingSet := ∅
  multiplier := 0
  hatG := 1
  aStar := 0

/-- The initial stage with no pending entering constraint. -/
def initialControlState : DualMethodControlState 3 2 where
  stage := initialStage
  entering := none

/-- The initial stage with row zero recorded as the entering constraint. -/
def selectedFirstConstraintState : DualMethodControlState 3 2 where
  stage := initialStage
  entering := some 0

/-- The stage at `(-1, 2, 0)ᵀ` with objective `-7 / 2` and working set `{0}`. -/
def afterFirstFullStepStage : DualMethodState 3 2 where
  x := firstIterate
  objectiveValue := -7 / 2
  workingSet := {0}
  multiplier := firstMultiplier
  hatG := firstHatG
  aStar := firstAStar

/-- The stage after the first full step with no pending entering constraint. -/
def afterFirstFullStepControlState : DualMethodControlState 3 2 where
  stage := afterFirstFullStepStage
  entering := none

/-- The stage after the first full step with row one recorded as the entering constraint. -/
def selectedSecondConstraintState : DualMethodControlState 3 2 where
  stage := afterFirstFullStepStage
  entering := some 1

/-- The stage at `(-1, 3 / 2, 1 / 2)ᵀ` with objective `-13 / 4` and both rows active. -/
def afterSecondFullStepStage : DualMethodState 3 2 where
  x := solution
  objectiveValue := -13 / 4
  workingSet := insert 0 ({1} : Finset (Fin 2))
  multiplier := finalMultiplier
  hatG := secondHatG
  aStar := secondAStar

/-- The terminal stage with no pending entering constraint. -/
def afterSecondFullStepControlState : DualMethodControlState 3 2 where
  stage := afterSecondFullStepStage
  entering := none

/-- The first residual is the affine form
`-1 + x 0 + x 1 + x 2`. -/
lemma residual_zero (x : EuclideanSpace ℝ (Fin 3)) :
    problem.residual x 0 = (-1 : ℝ) + x 0 + x 1 + x 2 := by
  -- Expand the residual definition and simplify the first inequality row.
  rw [DualMethodProblem.residual_apply]
  simp [problem, constraintBound,
    constraintMatrix, Matrix.vecHead, Matrix.vecTail]
  ring_nf

/-- The second residual is the affine form
`-1 + x 1 - x 2`. -/
lemma residual_one (x : EuclideanSpace ℝ (Fin 3)) :
    problem.residual x 1 = (-1 : ℝ) + x 1 - x 2 := by
  -- Expand the residual definition and simplify the second inequality row.
  rw [DualMethodProblem.residual_apply]
  simp [problem, constraintBound,
    constraintMatrix, Matrix.vecHead, Matrix.vecTail]
  ring_nf

/-- The initial control state is consistent with the quadratic program. -/
lemma initialControlConsistent :
    IsDualMethodConsistentControlState
      problem
      initialControlState := by
  refine ⟨?_, ?_⟩
  · change IsDualMethodConsistentState problem initialStage
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- The initial projected inverse Hessian is `G⁻¹ = I`, since the active-set inverse is zero.
      simp [initialStage, problem,
        inverseHessian, DualMethodProblem.constraintTranspose]
    · -- The empty active set makes both the support and identity clauses vacuous.
      rw [isDualMethodActiveSetInverse_iff]
      constructor
      · intro i hi
        ext j
        fin_cases i <;> fin_cases j <;> simp [initialStage]
      · intro i j hi hj
        exfalso
        simpa [initialStage] using hi
    · -- Evaluating the stored objective at `(0, 3, 1)` gives `-5`.
      rw [objective_apply]
      simp [initialStage, initialPoint]
      norm_num
    · -- No constraint lies in the empty working set.
      intro i hi
      simpa [initialStage] using hi
    · -- The active-row annihilation condition is vacuous for the empty working set.
      intro entering i hi
      simpa [initialStage] using hi
  · -- The zero multiplier is supported on the empty working set.
    rw [dualMethodMultiplierSupported_iff]
    intro i hi
    simpa [initialControlState, initialStage]

/-- Recording row zero leaves the initial stage consistent, with the multiplier still zero. -/
private lemma selectedFirstConstraintControlConsistent :
    IsDualMethodConsistentControlState
      problem
      selectedFirstConstraintState := by
  refine ⟨initialControlConsistent.stage_consistent, ?_⟩
  -- The multiplier is still zero, so it is supported on `{0}`.
  rw [dualMethodMultiplierSupported_iff]
  intro i hi
  simp [selectedFirstConstraintState, initialStage]

/-- The iterate, matrices, and multiplier after the first full step form a consistent
control state with the first row active. -/
lemma afterFirstFullStepControlConsistent :
    IsDualMethodConsistentControlState
      problem
      afterFirstFullStepControlState := by
  refine ⟨?_, ?_⟩
  · change
      IsDualMethodConsistentState
        problem
        afterFirstFullStepStage
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- The stored `Ĝ₂` is exactly `G⁻¹ (I - Aᵀ A₂^*)`.
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [afterFirstFullStepStage, problem,
          inverseHessian, firstHatG,
          constraintMatrix, firstAStar,
          DualMethodProblem.constraintTranspose, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.sum_univ_three]
    · -- The full-size active-set inverse vanishes off `{0}` and is the identity on the active row.
      rw [isDualMethodActiveSetInverse_iff]
      constructor
      · intro i hi
        fin_cases i
        · exfalso
          simpa [afterFirstFullStepStage] using hi
        · ext j
          fin_cases j <;>
            norm_num [afterFirstFullStepStage, firstAStar]
      · intro i j hi hj
        fin_cases i
        · fin_cases j
          · simp [afterFirstFullStepStage, problem,
              firstAStar, constraintMatrix,
              DualMethodProblem.constraintTranspose, Matrix.mul_apply, Fin.sum_univ_three,
              vecHead, vecTail]
            norm_num
          · exfalso
            simpa [afterFirstFullStepStage] using hj
        · exfalso
          simpa [afterFirstFullStepStage] using hi
    · -- Evaluating the objective at `x₂ = (-1, 2, 0)` gives the stored value `-7 / 2`.
      rw [objective_apply]
      simp [afterFirstFullStepStage, firstIterate]
      norm_num
    · -- The only active constraint after the first full step is the first residual, which is zero.
      intro i hi
      fin_cases i
      · norm_num [afterFirstFullStepStage, problem,
          DualMethodProblem.residual_apply, constraintBound,
          constraintMatrix, firstIterate]
      · exfalso
        simpa [afterFirstFullStepStage] using hi
    · -- Every direction `Ĝ₂ a_i` is annihilated by the active first row.
      intro entering i hi
      fin_cases i
      · fin_cases entering <;>
          simp [afterFirstFullStepStage, problem,
            constraintMatrix, firstHatG,
            DualMethodProblem.constraint, DualMethodProblem.constraintTranspose,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
            EuclideanSpace.single, Matrix.toEuclideanLin, vecHead, vecTail]
        all_goals norm_num
      · exfalso
        simpa [afterFirstFullStepStage] using hi
  · -- The multiplier `(1, 0)` is supported on the singleton working set `{0}`.
    rw [dualMethodMultiplierSupported_iff]
    intro i hi
    fin_cases i
    · simp [afterFirstFullStepControlState,
        afterFirstFullStepStage] at hi
    · simp [afterFirstFullStepControlState,
        afterFirstFullStepStage, firstMultiplier,
        multiplierPoint]

/-- Recording row one preserves consistency, since the stage is unchanged and the allowed
multiplier support now includes both rows. -/
private lemma selectedSecondConstraintControlConsistent :
    IsDualMethodConsistentControlState
      problem
      selectedSecondConstraintState := by
  refine ⟨afterFirstFullStepControlConsistent.stage_consistent, ?_⟩
  -- With entering index `1`, the allowed support is the whole set of constraints.
  rw [dualMethodMultiplierSupported_iff]
  intro i hi
  fin_cases i <;>
    simp [selectedSecondConstraintState,
      afterFirstFullStepStage] at hi

/-- The final iterate, matrices, and multiplier form a consistent control state with both rows
active. -/
lemma afterSecondFullStepControlConsistent :
    IsDualMethodConsistentControlState
      problem
      afterSecondFullStepControlState := by
  refine ⟨?_, ?_⟩
  · change
      IsDualMethodConsistentState
        problem
        afterSecondFullStepStage
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- The stored final projected inverse Hessian is `G⁻¹ (I - Aᵀ A₃^*)`.
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [afterSecondFullStepStage, problem,
          inverseHessian, secondHatG,
          constraintMatrix, secondAStar,
          DualMethodProblem.constraintTranspose, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.sum_univ_three]
    · -- With both inequalities active, `A₃^*` is the full active-set inverse on `{0, 1}`.
      rw [isDualMethodActiveSetInverse_iff]
      constructor
      · intro i hi
        exfalso
        fin_cases i <;> simpa [afterSecondFullStepStage] using hi
      · intro i j hi hj
        fin_cases i <;> fin_cases j <;>
          simp [afterSecondFullStepStage, problem,
            secondAStar, constraintMatrix,
            DualMethodProblem.constraintTranspose, Matrix.mul_apply, Fin.sum_univ_three,
            vecHead, vecTail]
        all_goals norm_num
    · -- The stored terminal objective value agrees with the displayed solution value.
      rw [objective_apply]
      simp [afterSecondFullStepStage, solution]
      norm_num
    · -- Both active residuals vanish at the stated solution.
      intro i hi
      fin_cases i
      · norm_num [afterSecondFullStepStage, problem,
          DualMethodProblem.residual_apply, constraintBound,
          constraintMatrix, solution]
      · norm_num [afterSecondFullStepStage, problem,
          DualMethodProblem.residual_apply, constraintBound,
          constraintMatrix, solution]
    · -- Every direction `Ĝ₃ a_i` is annihilated by both active rows at the terminal stage.
      intro entering i hi
      fin_cases entering <;> fin_cases i <;>
        simp [afterSecondFullStepStage, problem,
          constraintMatrix, secondHatG,
          DualMethodProblem.constraint, DualMethodProblem.constraintTranspose,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three, EuclideanSpace.single, Matrix.toEuclideanLin,
          vecHead, vecTail]
      all_goals norm_num
  · -- The final working set is all of `Fin 2`, so the support condition is vacuous.
    rw [dualMethodMultiplierSupported_iff]
    intro i hi
    fin_cases i <;>
      simp [afterSecondFullStepControlState,
        afterSecondFullStepStage] at hi

/-- Initialization starts at `x₁ = -G⁻¹ g = (0, 3, 1)ᵀ` with empty working set, zero
multiplier, `Ĝ₁ = G⁻¹`, and `A₁^* = 0`. -/
theorem initStep :
    DualMethodInitControlStep
      problem
      initialControlState := by
  refine ⟨initialControlConsistent, rfl, ?_⟩
  change DualMethodInitialization problem initialStage
  refine ⟨initialControlConsistent.stage_consistent, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · -- The stored initial point is exactly `-G⁻¹ g`.
    ext i
    fin_cases i <;>
      norm_num [initialStage,
        problem, initialPoint,
        inverseHessian, linearTerm]
  · -- The initialization objective identity evaluates to `-5`.
    simp [initialStage, problem,
      initialPoint, linearTerm, point,
      dotProduct, Fin.sum_univ_three, vecHead, vecTail]
    norm_num

/-- The first constraint enters at the initial point, where it has the largest positive residual. -/
theorem selectFirstConstraint :
    DualMethodSelectControlStep
      problem
      initialControlState
      selectedFirstConstraintState := by
  refine DualMethodSelectControlStep.mk 0 initialControlConsistent
    selectedFirstConstraintControlConsistent rfl rfl rfl ?_
  change DualMethodSelectionStep problem initialStage 0
  refine ⟨initialControlConsistent.stage_consistent, ?_, ?_, ?_⟩
  · -- The first residual is maximal among the two initial positive residuals.
    rw [isMaxOn_univ_iff]
    intro i
    fin_cases i
    · exact le_rfl
    · norm_num [initialStage, problem,
        DualMethodProblem.residual_apply, constraintBound,
        constraintMatrix, initialPoint]
  · -- The chosen first residual is strictly positive.
    norm_num [initialStage, problem,
      DualMethodProblem.residual_apply, constraintBound,
      constraintMatrix, initialPoint]
  · -- The stored multiplier is zero in the entering coordinate.
    change (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0
    rfl

/-- The first full step has size `1`. -/
theorem firstFullStep_stepSize :
    firstStepSize = 1 := by
  rfl

/-- The first full step updates
`x₂ = x₁ + α₁ • d₁ = (-1, 2, 0)ᵀ`. -/
theorem firstFullStep_iterate :
    afterFirstFullStepControlState.stage.x =
      initialStage.x +
        firstStepSize • firstDirection := by
  -- Check the affine update `x₂ = x₁ + α₁ d₁` coordinatewise.
  ext i
  fin_cases i <;>
    norm_num [afterFirstFullStepControlState,
      afterFirstFullStepStage, initialStage,
      firstIterate, initialPoint,
      firstStepSize, firstDirection]

/-- The first full step updates the multiplier to
`barLambda₂ = (1, 0)ᵀ`. -/
theorem firstFullStep_multiplier :
    afterFirstFullStepControlState.stage.multiplier =
      firstMultiplier := by
  -- The stored multiplier after the first full step is definitionally `(1, 0)`.
  rfl

/-- The first full step inserts row zero into the empty working set. -/
theorem firstFullStep_workingSet :
    afterFirstFullStepControlState.stage.workingSet =
      insert 0 initialStage.workingSet := by
  -- Both sides name the singleton active set `{0}`.
  ext i
  fin_cases i <;> simp [afterFirstFullStepControlState,
    afterFirstFullStepStage, initialStage]

/-- The entering index before the first full step is zero. -/
theorem firstFullStep_entering :
    selectedFirstConstraintState.entering = some 0 := by
  -- The remembered entering index is definitionally the first inequality.
  rfl

/-- The first full step clears the entering index. -/
theorem firstFullStep_after_entering :
    afterFirstFullStepControlState.entering = none := by
  -- After the full step the control state returns to Step 2.
  rfl

/-- The first full-step direction is
`d₁ = Ĝ₁ a₁ = (-1, -1, -1)ᵀ`. -/
theorem firstFullStep_direction :
    firstDirection =
      initialStage.hatG.mulVec
        (problem.constraint 0) := by
  -- The initial projected inverse Hessian is the identity, so the direction is the first
  -- constraint normal itself.
  ext i
  fin_cases i <;>
    norm_num [firstDirection, initialStage,
      problem, constraintMatrix, hessian,
      DualMethodProblem.constraint, DualMethodProblem.constraintTranspose]

/-- The first full-step dual search is
`y₁ = A₁^* a₁ = 0`. -/
theorem firstFullStep_dualSearch :
    firstDualSearch =
      initialStage.aStar.mulVec
        (problem.constraint 0) := by
  -- The initial active-set inverse is zero, so the first dual search vanishes.
  ext i
  fin_cases i <;>
    norm_num [firstDualSearch, initialStage,
      problem, constraintMatrix,
      constraintBound, DualMethodProblem.constraint,
      DualMethodProblem.constraintTranspose]

/-- The first full step is in the nonblocking branch because the
working set is empty. -/
theorem firstFullStep_noBlocking :
    ¬ HasPositiveWorkingComponent
      initialStage.workingSet
      firstDualSearch := by
  -- The initial working set is empty, so Step 3 has no blocking index.
  rw [hasPositiveWorkingComponent_iff]
  rintro ⟨i, hi, _⟩
  simp [initialStage] at hi

/-- The first step size is the row-zero residual divided by that row applied to the first
search direction, giving `3 / 3 = 1`. -/
theorem firstFullStep_stepSize_ratio :
    firstStepSize =
      problem.residual initialStage.x 0 /
        (problem.Aineq.mulVec firstDirection) 0 := by
  -- Evaluate the residual and directional derivative explicitly to recover `α₁ = 1`.
  norm_num [firstStepSize, initialStage,
    problem, DualMethodProblem.residual_apply,
    constraintBound, constraintMatrix,
    initialPoint, firstDirection]

/-- The first objective update adds the step size times the directional row value times
the sum of half the step size and the entering multiplier. -/
theorem firstFullStep_objectiveValue :
    afterFirstFullStepControlState.stage.objectiveValue =
      initialStage.objectiveValue +
        firstStepSize *
          (problem.Aineq.mulVec firstDirection) 0 *
          ((1 / 2 : ℝ) * firstStepSize +
            initialStage.multiplier 0) := by
  -- The stored objective value matches the quadratic full-step update formula numerically.
  norm_num [afterFirstFullStepControlState,
    afterFirstFullStepStage, initialStage,
    firstStepSize, problem,
    constraintMatrix, firstDirection]

/-- The first full-step multiplier is obtained from the
standard pivot update formula. -/
theorem firstFullStep_multiplierPivot :
    firstMultiplier =
      multiplierPivotUpdate
        initialStage.multiplier
        firstDualSearch
        0
        firstStepSize := by
  -- The pivot update adds the new entering component and leaves the zero dual search unchanged.
  ext i
  fin_cases i <;>
    norm_num [firstMultiplier, multiplierPivotUpdate,
      initialStage, firstDualSearch,
      firstStepSize]

/-- The first iterate `(-1, 2, 0)ᵀ` lies on the first constraint hyperplane. -/
theorem firstIterate_mem_firstConstraintEqualitySet :
    firstIterate ∈ {x | problem.residual x 0 = 0} := by
  change problem.residual firstIterate 0 = 0
  rw [residual_zero]
  change (-1 : ℝ) + -1 + 2 + 0 = 0
  norm_num

/-- After the first full step, `x₂ = (-1, 2, 0)ᵀ` minimizes
the inherited quadratic-program objective on the affine set obtained by replacing the first
inequality by the equality `r₁(x) = 0`. -/
theorem firstIterate_isMinOn_firstConstraintEqualitySet :
    IsMinOn
      problem.toQuadraticProgram.objective
      {x | problem.residual x 0 = 0}
      firstIterate := by
  -- On the first equality-constrained subproblem, the gap reduces to a sum of squares.
  intro x hx
  show problem.toQuadraticProgram.objective firstIterate ≤
    problem.toQuadraticProgram.objective x
  have hx0 : problem.residual x 0 = 0 := hx
  have hgap :
      problem.toQuadraticProgram.objective x -
        problem.toQuadraticProgram.objective firstIterate =
        (1 / 2 : ℝ) * ((x 0 + 1)^2 + (x 1 - 2)^2 + x 2^2) -
          problem.residual x 0 := by
    -- Expand the objective and the first residual into explicit coordinates.
    rw [objective_apply, objective_apply]
    simp [firstIterate]
    rw [DualMethodProblem.residual_apply]
    simp [problem, constraintBound,
      constraintMatrix, Matrix.vecHead, Matrix.vecTail]
    ring_nf
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((x 0 + 1)^2 + (x 1 - 2)^2 + x 2^2) := by
    -- Each square term is nonnegative, so the whole quadratic gap term is nonnegative.
    nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 2), sq_nonneg (x 2)]
  nlinarith [hgap, hx0, hnonneg]

/-- The second constraint enters at the first iterate, since its residual is positive and
the first residual is zero. -/
theorem selectSecondConstraint :
    DualMethodSelectControlStep
      problem
      afterFirstFullStepControlState
      selectedSecondConstraintState := by
  refine DualMethodSelectControlStep.mk 1 afterFirstFullStepControlConsistent
    selectedSecondConstraintControlConsistent rfl rfl rfl ?_
  change
    DualMethodSelectionStep
      problem
      afterFirstFullStepStage
      1
  refine ⟨afterFirstFullStepControlConsistent.stage_consistent, ?_, ?_, ?_⟩
  · -- At `x₂`, the second residual is maximal because the first residual is already zero.
    rw [isMaxOn_univ_iff]
    intro i
    fin_cases i
    · norm_num [afterFirstFullStepStage, problem,
        DualMethodProblem.residual_apply, constraintBound,
        constraintMatrix, firstIterate]
    · exact le_rfl
  · -- The second residual remains strictly positive at the first iterate.
    norm_num [afterFirstFullStepStage, problem,
      DualMethodProblem.residual_apply, constraintBound,
      constraintMatrix, firstIterate]
  · -- The first full-step multiplier vanishes in the second coordinate.
    change firstMultiplier 1 = 0
    norm_num [firstMultiplier, multiplierPoint]

/-- The second full step has size `1 / 2`. -/
theorem secondFullStep_stepSize :
    secondStepSize = 1 / 2 := by
  rfl

/-- The second full step updates
`x₃ = x₂ + (1 / 2) • d₂ = (-1, 3 / 2, 1 / 2)ᵀ`. -/
theorem secondFullStep_iterate :
    afterSecondFullStepControlState.stage.x =
      afterFirstFullStepStage.x +
        secondStepSize • secondDirection := by
  -- Check the affine update `x₃ = x₂ + α₂ d₂` coordinatewise.
  ext i
  fin_cases i <;>
    norm_num [afterSecondFullStepControlState,
      afterSecondFullStepStage, afterFirstFullStepStage,
      solution, firstIterate,
      secondStepSize, secondDirection]

/-- The second full step updates the multiplier to
`barLambda₃ = (1, 1 / 2)ᵀ`. -/
theorem secondFullStep_multiplier :
    afterSecondFullStepControlState.stage.multiplier =
      finalMultiplier := by
  -- The stored multiplier after the second full step is definitionally `(1, 1 / 2)`.
  rfl

/-- The second full step inserts row one into the working set `{0}`. -/
theorem secondFullStep_workingSet :
    afterSecondFullStepControlState.stage.workingSet =
      insert 1 afterFirstFullStepStage.workingSet := by
  -- Both sides name the final active set `{0, 1}`.
  ext i
  fin_cases i <;> simp [afterSecondFullStepControlState,
    afterSecondFullStepStage, afterFirstFullStepStage]

/-- The entering index before the second full step is one. -/
theorem secondFullStep_entering :
    selectedSecondConstraintState.entering = some 1 := by
  -- The remembered entering index is definitionally the second inequality.
  rfl

/-- The second full step clears the entering index. -/
theorem secondFullStep_after_entering :
    afterSecondFullStepControlState.entering = none := by
  -- After the full step the control state returns to Step 2.
  rfl

/-- The second full-step direction is
`d₂ = Ĝ₂ a₂ = (0, -1, 1)ᵀ`. -/
theorem secondFullStep_direction :
    secondDirection =
      afterFirstFullStepStage.hatG.mulVec
        (problem.constraint 1) := by
  -- Multiply the stored projected inverse Hessian by the second constraint normal and
  -- simplify the resulting coordinates.
  ext i
  fin_cases i <;>
    simp [secondDirection, afterFirstFullStepStage,
      firstHatG, problem, constraintMatrix,
      DualMethodProblem.constraint, DualMethodProblem.constraintTranspose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, EuclideanSpace.single, Matrix.toEuclideanLin]
  all_goals ring_nf

/-- The second full-step dual search is
`y₂ = A₂^* a₂ = 0`. -/
theorem secondFullStep_dualSearch :
    secondDualSearch =
      afterFirstFullStepStage.aStar.mulVec
        (problem.constraint 1) := by
  -- The stored active-set inverse sends the second constraint normal to zero in this example.
  ext i
  fin_cases i <;>
    simp [secondDualSearch, afterFirstFullStepStage,
      firstAStar, problem, constraintMatrix,
      DualMethodProblem.constraint, DualMethodProblem.constraintTranspose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, EuclideanSpace.single, Matrix.toEuclideanLin]

/-- The second full step is in the nonblocking branch because
the dual search has no positive working-set component. -/
theorem secondFullStep_noBlocking :
    ¬ HasPositiveWorkingComponent
      afterFirstFullStepStage.workingSet
      secondDualSearch := by
  -- The only active component of the dual search is zero, so the full-step branch is nonblocking.
  rw [hasPositiveWorkingComponent_iff]
  rintro ⟨i, hi, hpos⟩
  fin_cases i
  · simp [secondDualSearch] at hpos
  · simp [afterFirstFullStepStage] at hi

/-- The second step size is the row-one residual divided by that row applied to the second
search direction, giving `1 / 2`. -/
theorem secondFullStep_stepSize_ratio :
    secondStepSize =
      problem.residual afterFirstFullStepStage.x 1 /
        (problem.Aineq.mulVec secondDirection) 1 := by
  -- Evaluate the residual and directional derivative explicitly to recover `α₂ = 1 / 2`.
  norm_num [secondStepSize, afterFirstFullStepStage,
    problem, DualMethodProblem.residual_apply,
    constraintBound, constraintMatrix,
    firstIterate, secondDirection]

/-- The second objective update adds the step size times the directional row value times
the sum of half the step size and the entering multiplier. -/
theorem secondFullStep_objectiveValue :
    afterSecondFullStepControlState.stage.objectiveValue =
      afterFirstFullStepStage.objectiveValue +
        secondStepSize *
          (problem.Aineq.mulVec secondDirection) 1 *
          ((1 / 2 : ℝ) * secondStepSize +
            afterFirstFullStepStage.multiplier 1) := by
  -- The stored objective value matches the quadratic full-step update formula numerically.
  norm_num [afterSecondFullStepControlState,
    afterSecondFullStepStage, afterFirstFullStepStage,
    secondStepSize, problem,
    constraintMatrix, secondDirection,
    firstMultiplier]

/-- The second full-step multiplier is obtained from the
standard pivot update formula. -/
theorem secondFullStep_multiplierPivot :
    finalMultiplier =
      multiplierPivotUpdate
        afterFirstFullStepStage.multiplier
        secondDualSearch
        1
        secondStepSize := by
  -- The second pivot update adds `1 / 2` in the entering coordinate and leaves the zero
  -- dual search unchanged.
  ext i
  fin_cases i <;>
    norm_num [finalMultiplier, multiplierPivotUpdate,
      afterFirstFullStepStage, secondDualSearch,
      secondStepSize, firstMultiplier]

/-- The objective value at `(-1, 3 / 2, 1 / 2)ᵀ` is `-13 / 4`. -/
lemma solution_objective :
    problem.toQuadraticProgram.objective solution =
      (-13 / 4 : ℝ) := by
  -- Evaluate the displayed quadratic objective at the candidate solution.
  rw [objective_apply]
  simp [solution]
  norm_num

/-- The objective gap to the stated solution splits into
nonnegative square terms and residual corrections. -/
lemma objectiveGapToSolution (x : EuclideanSpace ℝ (Fin 3)) :
    problem.toQuadraticProgram.objective x -
      problem.toQuadraticProgram.objective solution =
      (1 / 2 : ℝ) * ((x 0 + 1)^2 + (x 1 - 3 / 2)^2 + (x 2 - 1 / 2)^2) -
        problem.residual x 0 -
        (1 / 2 : ℝ) * problem.residual x 1 := by
  -- Expand the objective and both residuals into coordinates.
  rw [objective_apply, objective_apply]
  simp [solution]
  rw [residual_zero, residual_one]
  ring_nf

/-- The second full step terminates at `(-1, 3 / 2, 1 / 2)ᵀ` with both residuals zero. -/
theorem terminalStop :
    DualMethodStopControlStep
      problem
      afterSecondFullStepControlState := by
  refine ⟨afterSecondFullStepControlConsistent, rfl, ?_⟩
  change DualMethodTerminalStep problem afterSecondFullStepStage
  refine ⟨afterSecondFullStepControlConsistent.stage_consistent, ?_⟩
  -- The terminal Step-2 check succeeds because both residuals are exactly zero at `x₃`.
  rw [DualMethodState.terminated_iff]
  intro i
  fin_cases i
  · norm_num [afterSecondFullStepStage, problem,
      DualMethodProblem.residual_apply, constraintBound,
      constraintMatrix, solution]
  · norm_num [afterSecondFullStepStage, problem,
      DualMethodProblem.residual_apply, constraintBound,
      constraintMatrix, solution]

/-- The solution `(-1, 3 / 2, 1 / 2)ᵀ` satisfies both inequality constraints. -/
theorem solution_mem_feasibleSet :
    solution ∈ problem.feasibleSet := by
  rw [mem_feasibleSet_iff]
  change -(-1 : ℝ) - 3 / 2 - 1 / 2 ≥ -1 ∧ (1 / 2 : ℝ) - 3 / 2 ≥ -1
  norm_num

/-- The feasible quadratic program with constraints
`-x 0 - x 1 - x 2 ≥ -1` and `x 2 - x 1 ≥ -1` is minimized at
`(-1, 3 / 2, 1 / 2)ᵀ`. -/
theorem solution_isMinOn :
    IsMinOn
      problem.toQuadraticProgram.objective
      problem.feasibleSet
      solution := by
  -- Compare any feasible point to the stated solution through the explicit objective-gap identity.
  intro x hx
  show problem.toQuadraticProgram.objective solution ≤
    problem.toQuadraticProgram.objective x
  have hres := (DualMethodProblem.mem_feasibleSet_iff problem x).mp hx
  have hres0 : problem.residual x 0 ≤ 0 := hres 0
  have hres1 : problem.residual x 1 ≤ 0 := hres 1
  have hnonneg :
      0 ≤
        (1 / 2 : ℝ) * ((x 0 + 1)^2 + (x 1 - 3 / 2)^2 + (x 2 - 1 / 2)^2) -
          problem.residual x 0 -
          (1 / 2 : ℝ) * problem.residual x 1 := by
    -- Feasibility makes the residual corrections nonnegative, and the square terms are
    -- obviously nonnegative.
    nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 3 / 2), sq_nonneg (x 2 - 1 / 2),
      hres0, hres1]
  nlinarith [objectiveGapToSolution x, hnonneg]

/-- A feasible point with objective value at most that of `solution` equals `solution`. -/
theorem eq_solution_of_mem_feasibleSet_of_objective_le
    (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ problem.feasibleSet)
    (hobj :
      problem.toQuadraticProgram.objective x ≤
        problem.toQuadraticProgram.objective solution) :
    x = solution := by
  -- The gap identity and feasibility force every nonnegative term to vanish.
  have hres := (DualMethodProblem.mem_feasibleSet_iff problem x).mp hx
  have hres0 : problem.residual x 0 ≤ 0 := hres 0
  have hres1 : problem.residual x 1 ≤ 0 := hres 1
  have hnonneg :
      0 ≤
        (1 / 2 : ℝ) * ((x 0 + 1)^2 + (x 1 - 3 / 2)^2 + (x 2 - 1 / 2)^2) -
          problem.residual x 0 -
          (1 / 2 : ℝ) * problem.residual x 1 := by
    -- Feasibility makes the residual corrections nonnegative, and the square terms are
    -- obviously nonnegative.
    nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 3 / 2), sq_nonneg (x 2 - 1 / 2),
      hres0, hres1]
  have hle :
      problem.toQuadraticProgram.objective x -
        problem.toQuadraticProgram.objective solution ≤ 0 := by
    -- The assumed objective comparison is exactly the nonpositive gap statement.
    linarith
  have hzero :
      (1 / 2 : ℝ) * ((x 0 + 1)^2 + (x 1 - 3 / 2)^2 + (x 2 - 1 / 2)^2) -
        problem.residual x 0 -
        (1 / 2 : ℝ) * problem.residual x 1 = 0 := by
    -- The gap is squeezed between `0` and itself.
    nlinarith [objectiveGapToSolution x, hnonneg, hle]
  have hx0 : x 0 = -1 := by
    -- Vanishing of the nonnegative decomposition forces the first square term to vanish.
    nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 3 / 2), sq_nonneg (x 2 - 1 / 2),
      hres0, hres1, hzero]
  have hx1 : x 1 = 3 / 2 := by
    -- Vanishing of the nonnegative decomposition forces the second square term to vanish.
    nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 3 / 2), sq_nonneg (x 2 - 1 / 2),
      hres0, hres1, hzero]
  have hx2 : x 2 = 1 / 2 := by
    -- Vanishing of the nonnegative decomposition forces the third square term to vanish.
    nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 3 / 2), sq_nonneg (x 2 - 1 / 2),
      hres0, hres1, hzero]
  -- Reassemble the point from its three coordinates.
  ext i
  fin_cases i <;> simp [solution, hx0, hx1, hx2]

end ReasLib.Optimization.TwoConstraintQuadratic
