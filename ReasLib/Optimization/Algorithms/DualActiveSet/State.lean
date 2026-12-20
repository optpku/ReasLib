/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# State and invariants of the dual active-set method

The method treats an inequality-constrained quadratic program with a supplied
Hessian inverse. Its state records the primal iterate, multipliers, working set,
and matrices used to keep working-set constraints tight during a pivot. Residuals
identify violated constraints and certify termination once they are all nonpositive.
An optional entering constraint persists across pivots, and a minimum ratio of
multiplier to positive dual-search component determines a leaving constraint.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace DualActiveSet

variable {n m : ℕ}

/-- An inequality-only quadratic program for the dual active-set method consists of
`QuadraticProgram n 0 m` and a two-sided inverse `Ginv` of its Hessian `G`. The inherited
inequality `Aineq x ≥ bineq` means `(Aineq.mulVec x) i ≥ bineq i` for every row `i`. -/
structure DualMethodProblem (n m : ℕ) extends QuadraticProgram n 0 m where
  Ginv : Matrix (Fin n) (Fin n) ℝ
  G_mul_Ginv : G * Ginv = 1
  Ginv_mul_G : Ginv * G = 1

namespace DualMethodProblem

/-- The transpose of the inherited inequality matrix, used in the full-size correction product
with the active-set inverse. -/
abbrev constraintTranspose (P : DualMethodProblem n m) : Matrix (Fin n) (Fin m) ℝ :=
  P.Aineq.transpose

/-- The `i`-th constraint normal `a_i` of `P`, viewed as a vector in `ℝ^n`. -/
abbrev constraint (P : DualMethodProblem n m) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin P.constraintTranspose (EuclideanSpace.single i (1 : ℝ))

/-- The residual vector `r(x)` of the inequality system, with entries
`r_i(x) = b_i - a_iᵀ x`. -/
def residual (P : DualMethodProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun i ↦ P.bineq i - (P.Aineq.mulVec x) i

/-- Evaluating `residual` at `i` gives `b_i - a_iᵀ x`. -/
theorem residual_apply (P : DualMethodProblem n m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    P.residual x i = P.bineq i - (P.Aineq.mulVec x) i :=
  by simp [DualMethodProblem.residual]

/-- Membership in the inherited feasible set is exactly the coordinatewise residual condition
`r_i(x) ≤ 0`. -/
theorem mem_feasibleSet_iff (P : DualMethodProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.toQuadraticProgram.feasibleSet ↔ ∀ i : Fin m, P.residual x i ≤ 0 := by
  rw [QuadraticProgram.mem_feasibleSet_iff]
  constructor
  · intro hx i
    rw [P.residual_apply]
    exact sub_nonpos.mpr (hx.2 i)
  · intro hx
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i
      exact Fin.elim0 i
    · have hi : P.bineq i - (P.Aineq.mulVec x) i ≤ 0 := by
        simpa [P.residual_apply] using hx i
      exact sub_nonpos.mp hi

end DualMethodProblem

/-- A point `x` has a positive residual for `P` when at least one inequality constraint is
violated strictly. -/
def HasPositiveResidual (P : DualMethodProblem n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ i : Fin m, 0 < P.residual x i

/-- The set of indices `{i | i ∈ workingSet ∧ 0 < y i}` is nonempty exactly when the
full-size dual search vector `y` has a positive component on the working set. -/
def HasPositiveWorkingComponent
    (workingSet : Finset (Fin m)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ i : Fin m, i ∈ workingSet ∧ 0 < y i

/-- A positive working-set component of the dual search vector is witnessed by an index
in the working set with a strictly positive entry. -/
theorem hasPositiveWorkingComponent_iff
    (workingSet : Finset (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    HasPositiveWorkingComponent workingSet y ↔
      ∃ i : Fin m, i ∈ workingSet ∧ 0 < y i :=
  Iff.rfl

/-- A leaving index lies in the working set, has a positive dual-search component, and
attains the minimum ratio `multiplier i / y i` over the positive working-set components of `y`.
The step bound `α` is the attained ratio. -/
def IsDualMethodLeavingIndex
    (workingSet : Finset (Fin m))
    (multiplier y : EuclideanSpace ℝ (Fin m)) (α : ℝ) (leaving : Fin m) : Prop :=
  leaving ∈ workingSet ∧
    0 < y leaving ∧
    α = multiplier leaving / y leaving ∧
    ∀ i : Fin m, i ∈ workingSet → 0 < y i → α ≤ multiplier i / y i

/-- The leaving-index criterion requires working-set membership, a positive denominator,
and attainment of the minimum multiplier-to-search ratio `α`. -/
theorem isDualMethodLeavingIndex_iff
    (workingSet : Finset (Fin m))
    (multiplier y : EuclideanSpace ℝ (Fin m)) (α : ℝ) (leaving : Fin m) :
    IsDualMethodLeavingIndex workingSet multiplier y α leaving ↔
      leaving ∈ workingSet ∧
        0 < y leaving ∧
        α = multiplier leaving / y leaving ∧
        ∀ i : Fin m, i ∈ workingSet → 0 < y i → α ≤ multiplier i / y i :=
  Iff.rfl

/-- The dual-method multiplier update `λ + α(-y, 1)` encoded on a full-size multiplier vector:
every coordinate is shifted by `-α y_i`, with an additional `+α` at the entering index. -/
def multiplierPivotUpdate
    (multiplier y : EuclideanSpace ℝ (Fin m)) (entering : Fin m) (α : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  multiplier + α • (EuclideanSpace.single entering (1 : ℝ) - y)

/-- Evaluating `multiplierPivotUpdate` at a coordinate gives the full-size version of
`λ + α(-y, 1)`. -/
theorem multiplierPivotUpdate_apply
    (multiplier y : EuclideanSpace ℝ (Fin m)) (entering : Fin m) (α : ℝ) (i : Fin m) :
    multiplierPivotUpdate multiplier y entering α i =
      multiplier i + α * (EuclideanSpace.single entering (1 : ℝ) i - y i) :=
  rfl

/-- A full-size multiplier vector is supported on the working set together with the
remembered entering index, if any. Before selection it is supported on the working set alone. -/
def DualMethodMultiplierSupported
    (workingSet : Finset (Fin m))
    (entering : Option (Fin m))
    (multiplier : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i : Fin m,
    i ∉ Option.elim entering workingSet (fun p ↦ insert p workingSet) →
      multiplier i = 0

/-- The full-size multiplier vanishes at each index outside the working set and optional
entering index. -/
theorem dualMethodMultiplierSupported_iff
    (workingSet : Finset (Fin m))
    (entering : Option (Fin m))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    DualMethodMultiplierSupported workingSet entering multiplier ↔
      ∀ i : Fin m,
        i ∉ Option.elim entering workingSet (fun p ↦ insert p workingSet) →
          multiplier i = 0 :=
  Iff.rfl

/-- The residual test for termination requires `r_i(x) ≤ 0` for every constraint `i`. -/
def IsDualMethodTerminalState
    (P : DualMethodProblem n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, P.residual x i ≤ 0

/-- The terminal residual test is equivalent to coordinatewise nonpositivity. -/
theorem isDualMethodTerminalState_iff
    (P : DualMethodProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    IsDualMethodTerminalState P x ↔ ∀ i : Fin m, P.residual x i ≤ 0 :=
  Iff.rfl

/-- The infeasible-stop test requires a positive residual, zero primal direction, and no
positive component of the dual search vector on the working set. In this branch there is no
finite blocking ratio. -/
def IsDualMethodInfeasibleState
    (P : DualMethodProblem n m)
    (x direction : EuclideanSpace ℝ (Fin n))
    (workingSet : Finset (Fin m))
    (dualSearch : EuclideanSpace ℝ (Fin m)) : Prop :=
  HasPositiveResidual P x ∧
    direction = 0 ∧
    ¬ HasPositiveWorkingComponent workingSet dualSearch

/-- The infeasible-stop test consists of strict violation of some constraint, zero primal
direction, and absence of a positive working-set component of the dual search vector. -/
theorem isDualMethodInfeasibleState_iff
    (P : DualMethodProblem n m)
    (x direction : EuclideanSpace ℝ (Fin n))
    (workingSet : Finset (Fin m))
    (dualSearch : EuclideanSpace ℝ (Fin m)) :
    IsDualMethodInfeasibleState P x direction workingSet dualSearch ↔
      HasPositiveResidual P x ∧
        direction = 0 ∧
        ¬ HasPositiveWorkingComponent workingSet dualSearch :=
  Iff.rfl

/-- The full-size active-set inverse `Astar` has zero rows outside the working set, and
`Astar * P.constraintTranspose` restricts to the identity on the working-set indices. -/
def IsDualMethodActiveSetInverse
    (P : DualMethodProblem n m)
    (workingSet : Finset (Fin m))
    (Astar : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i : Fin m, i ∉ workingSet → Astar i = 0) ∧
    ∀ i j : Fin m, i ∈ workingSet → j ∈ workingSet →
      (Astar * P.constraintTranspose) i j = if i = j then 1 else 0

/-- The active-set inverse condition is equivalent to zero rows off the working set and
the entrywise identity for the product with the transposed constraint matrix on the working set. -/
theorem isDualMethodActiveSetInverse_iff
    (P : DualMethodProblem n m)
    (workingSet : Finset (Fin m))
    (Astar : Matrix (Fin m) (Fin n) ℝ) :
    IsDualMethodActiveSetInverse P workingSet Astar ↔
      (∀ i : Fin m, i ∉ workingSet → Astar i = 0) ∧
        ∀ i j : Fin m, i ∈ workingSet → j ∈ workingSet →
          (Astar * P.constraintTranspose) i j = if i = j then 1 else 0 :=
  Iff.rfl

/-- A single stage of the dual method stores the current primal iterate `x_k`, objective value
`f_k`, working set `S_k`, temporary multiplier `λ̄_k`, and the matrices `Ĝ_k` and `A_k^*`. -/
structure DualMethodState (n m : ℕ) where
  x : EuclideanSpace ℝ (Fin n)
  objectiveValue : ℝ
  workingSet : Finset (Fin m)
  multiplier : EuclideanSpace ℝ (Fin m)
  hatG : Matrix (Fin n) (Fin n) ℝ
  aStar : Matrix (Fin m) (Fin n) ℝ

/-- A dual active-set control state augments the stage data with an optional entering
constraint. The selection phase has `entering = none`. With `entering = some p`, subsequent
pivots continue with the fixed entering index `p`. -/
structure DualMethodControlState (n m : ℕ) where
  stage : DualMethodState n m
  entering : Option (Fin m)

/-- Enter the constraint selection phase with the given stage and no remembered constraint. -/
def DualMethodControlState.atSelection (stage : DualMethodState n m) :
    DualMethodControlState n m :=
  ⟨stage, none⟩

/-- A stage is consistent when `Ĝ_k = G⁻¹ (I - Aᵀ A_k^*)`, the stored `A_k^*` is a
full-size inverse on the working set, and the stored objective equals the quadratic objective at
`x_k`. Working-set constraints have zero residual, and each working-set row of `A` annihilates
every direction `Ĝ_k a_i`. The control-state invariant separately specifies multiplier support. -/
structure IsDualMethodConsistentState
    (P : DualMethodProblem n m) (s : DualMethodState n m) : Prop where
  hatG_eq :
    s.hatG = P.Ginv * (1 - P.constraintTranspose * s.aStar)
  aStar_spec :
    IsDualMethodActiveSetInverse P s.workingSet s.aStar
  objectiveValue_eq :
    s.objectiveValue = P.toQuadraticProgram.objective s.x
  workingSet_active :
    ∀ i : Fin m, i ∈ s.workingSet → P.residual s.x i = 0
  hatG_workingSet_annihilation :
    ∀ entering i : Fin m, i ∈ s.workingSet →
      (P.Aineq.mulVec (s.hatG.mulVec (P.constraint entering))) i = 0

/-- At a consistent stage, every working-set row of the inequality matrix is tight
at the primal iterate. -/
def IsDualMethodConsistentState.workingSet_eq
    {P : DualMethodProblem n m} {s : DualMethodState n m}
    (h : IsDualMethodConsistentState P s) :
    ∀ i ∈ s.workingSet, (P.Aineq.mulVec s.x) i = P.bineq i := by
  intro i hi
  have hResidual := h.workingSet_active i hi
  rw [P.residual_apply] at hResidual
  exact (sub_eq_zero.mp hResidual).symm

/-- A control state is consistent when its stage is consistent and the full-size
multiplier is supported on the working set together with any remembered entering index. -/
structure IsDualMethodConsistentControlState
    (P : DualMethodProblem n m)
    (s : DualMethodControlState n m) : Prop where
  stage_consistent : IsDualMethodConsistentState P s.stage
  multiplier_support :
    DualMethodMultiplierSupported s.stage.workingSet s.entering s.stage.multiplier

/-- A consistent stage whose multiplier vanishes off its working set gives a consistent
selection-phase control state with no remembered entering index. -/
def IsDualMethodConsistentControlState.atSelection
    {P : DualMethodProblem n m} {s : DualMethodState n m}
    (h : IsDualMethodConsistentState P s)
    (hSupported : ∀ i, i ∉ s.workingSet → s.multiplier i = 0) :
    IsDualMethodConsistentControlState P (DualMethodControlState.atSelection s) where
  stage_consistent := h
  multiplier_support := hSupported

/-- Forgetting the remembered entering index from a consistent control state recovers the
underlying stage consistency. -/
theorem isDualMethodConsistentControlState_toStage
    (P : DualMethodProblem n m)
    (s : DualMethodControlState n m)
    (h : IsDualMethodConsistentControlState P s) :
    IsDualMethodConsistentState P s.stage :=
  h.stage_consistent

/-- The dual method is active at a state exactly when some residual is positive. -/
def DualMethodState.active
    (s : DualMethodState n m) (P : DualMethodProblem n m) : Prop :=
  HasPositiveResidual P s.x

/-- The stage is active exactly when a constraint has strictly positive residual. -/
theorem DualMethodState.active_iff
    (s : DualMethodState n m) (P : DualMethodProblem n m) :
    s.active P ↔ ∃ i : Fin m, 0 < P.residual s.x i :=
  Iff.rfl

/-- The dual method is terminal at a state exactly when every residual is nonpositive. -/
def DualMethodState.terminated
    (s : DualMethodState n m) (P : DualMethodProblem n m) : Prop :=
  IsDualMethodTerminalState P s.x

/-- The stage is terminal exactly when `r_i(x) ≤ 0` for every constraint `i`. -/
theorem DualMethodState.terminated_iff
    (s : DualMethodState n m) (P : DualMethodProblem n m) :
    s.terminated P ↔ ∀ i : Fin m, P.residual s.x i ≤ 0 :=
  Iff.rfl

/-- A stage with no positive residual is terminal. -/
theorem DualMethodState.terminated_of_not_active
    (s : DualMethodState n m) (P : DualMethodProblem n m)
    (hInactive : ¬ s.active P) :
    s.terminated P := by
  rw [DualMethodState.terminated_iff, DualMethodState.active_iff] at *
  intro i
  by_contra hi
  exact hInactive ⟨i, lt_of_not_ge hi⟩

/-- A positive residual at `i` certifies that the state is active. -/
theorem DualMethodState.active_of_residual_pos
    (s : DualMethodState n m) (P : DualMethodProblem n m)
    {i : Fin m} (hi : 0 < P.residual s.x i) :
    s.active P :=
  ⟨i, hi⟩

/-- In a consistent state, any constraint with positive residual lies outside the working set,
since working-set constraints satisfy the active-set equation `r_i(x) = 0`. -/
theorem IsDualMethodConsistentState.not_mem_workingSet_of_residual_pos
    {P : DualMethodProblem n m} {s : DualMethodState n m}
    (h : IsDualMethodConsistentState P s)
    {i : Fin m} (hi : 0 < P.residual s.x i) :
    i ∉ s.workingSet := by
  intro hi_mem
  exact hi.ne' (h.workingSet_active i hi_mem)

end DualActiveSet
