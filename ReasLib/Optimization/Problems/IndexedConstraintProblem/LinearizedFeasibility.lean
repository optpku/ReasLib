/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem
public import ReasLib.Optimization.Optimality.FeasibleDirection
public import ReasLib.Analysis.Calculus.TangentCone.LocalMin
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Linearized feasible directions for indexed constraints

At a feasible point, a linearized feasible direction has zero directional derivative
for every equality constraint and nonnegative directional derivative for every tight
inequality. With differentiable active constraints, the positive tangent cone is
contained in the set of these directions. Abadie's constraint qualification asserts
equality of the two sets.

Under Abadie's qualification, a differentiable objective has nonnegative derivative
on every linearized feasible direction at a local minimum. In a proper normed space,
strict positivity on all nonzero linearized feasible directions suffices for a strict
local minimum.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 8.
-/

@[expose] public section

noncomputable section

namespace ReasLib.IndexedConstraintProblem

variable {ι X : Type*} {E I : Set ι} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every constraint function of `problem` is differentiable at `xStar`. -/
def HasDifferentiableConstraintsAt
    (problem : IndexedConstraintProblem ι X E I) (xStar : X) : Prop :=
  ∀ i, DifferentiableAt ℝ (problem.constraint i) xStar

/-- Unfolding formula for `HasDifferentiableConstraintsAt`. -/
@[simp] theorem hasDifferentiableConstraintsAt_iff
    (problem : IndexedConstraintProblem ι X E I) (xStar : X) :
    problem.HasDifferentiableConstraintsAt xStar ↔
      ∀ i, DifferentiableAt ℝ (problem.constraint i) xStar :=
  Iff.rfl

/-- Under `problem.HasDifferentiableConstraintsAt xStar`, each constraint of `problem` is
differentiable at `xStar`. -/
theorem HasDifferentiableConstraintsAt.differentiableAt
    {problem : IndexedConstraintProblem ι X E I} {xStar : X}
    (h : problem.HasDifferentiableConstraintsAt xStar) (i : ι) :
    DifferentiableAt ℝ (problem.constraint i) xStar :=
  h i

/-- Every active constraint function of `problem` is differentiable at `xStar`. -/
def HasDifferentiableActiveConstraintsAt
    (problem : IndexedConstraintProblem ι X E I) (xStar : X) : Prop :=
  ∀ i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar,
    DifferentiableAt ℝ (problem.constraint i) xStar

/-- Unfolding formula for `HasDifferentiableActiveConstraintsAt`. -/
@[simp] theorem hasDifferentiableActiveConstraintsAt_iff
    (problem : IndexedConstraintProblem ι X E I) (xStar : X) :
    problem.HasDifferentiableActiveConstraintsAt xStar ↔
      ∀ i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar,
        DifferentiableAt ℝ (problem.constraint i) xStar :=
  Iff.rfl

/-- Under `problem.HasDifferentiableActiveConstraintsAt xStar`, each active constraint of `problem`
is differentiable at `xStar`. -/
theorem HasDifferentiableActiveConstraintsAt.differentiableAt_of_mem
    {problem : IndexedConstraintProblem ι X E I} {xStar : X} {i : ι}
    (h : problem.HasDifferentiableActiveConstraintsAt xStar)
    (hi : i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar) :
    DifferentiableAt ℝ (problem.constraint i) xStar :=
  h i hi

/-- Differentiability of every constraint implies differentiability of every active constraint. -/
theorem HasDifferentiableConstraintsAt.hasDifferentiableActiveConstraintsAt
    {problem : IndexedConstraintProblem ι X E I} {xStar : X}
    (h : problem.HasDifferentiableConstraintsAt xStar) :
    problem.HasDifferentiableActiveConstraintsAt xStar := by
  intro i hi
  exact h.differentiableAt i

/-- The first-order pairing of the derivative of constraint `i` at `xStar` with the
direction `d`. In Euclidean coordinates this is `dᵀ ∇ c_i(xStar)` when the constraint
is differentiable. -/
def linearizedConstraintPairing
    (problem : IndexedConstraintProblem ι X E I)
    (xStar d : X) (i : ι) : ℝ :=
  fderiv ℝ (problem.constraint i) xStar d

/-- The constraint pairing evaluates the Fréchet derivative at `xStar` on `d`. -/
@[simp] theorem linearizedConstraintPairing_eq
    (problem : IndexedConstraintProblem ι X E I)
    (xStar d : X) (i : ι) :
    problem.linearizedConstraintPairing xStar d i =
      fderiv ℝ (problem.constraint i) xStar d :=
  rfl

/-- A linearized feasible direction `d` at a feasible point `xStar` requires differentiability
of every equality and tight inequality constraint at `xStar`. The derivative along `d`
vanishes for each equality and is nonnegative for each tight inequality. -/
structure IsLinearizedFeasibleDirectionAt
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X) : Prop where
  feasiblePoint : xStar ∈ problem.toMinimizationProblem.feasibleSet
  hasActiveConstraintGradientsAt : problem.HasDifferentiableActiveConstraintsAt xStar
  eq_pairing_eq_zero :
    ∀ i ∈ problem.equalityIndices, problem.linearizedConstraintPairing xStar d i = 0
  activeIneq_pairing_nonneg :
    ∀ i ∈ problem.activeInequalityIndices xStar, 0 ≤ problem.linearizedConstraintPairing xStar d i

/-- Linearized feasibility is equivalent to feasibility of the base point, active-constraint
differentiability, and the two directional derivative tests. -/
theorem isLinearizedFeasibleDirectionAt_iff
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X) :
    problem.IsLinearizedFeasibleDirectionAt xStar d ↔
      xStar ∈ problem.toMinimizationProblem.feasibleSet ∧
        problem.HasDifferentiableActiveConstraintsAt xStar ∧
          (∀ i ∈ problem.equalityIndices, problem.linearizedConstraintPairing xStar d i = 0) ∧
            ∀ i ∈ problem.activeInequalityIndices xStar,
              0 ≤ problem.linearizedConstraintPairing xStar d i := by
  constructor
  · intro h
    exact ⟨h.feasiblePoint, h.hasActiveConstraintGradientsAt, h.eq_pairing_eq_zero,
      h.activeIneq_pairing_nonneg⟩
  · rintro ⟨hfeas, hdiff, heq, hineq⟩
    exact ⟨hfeas, hdiff, heq, hineq⟩

/-- The set of all linearized feasible directions at `xStar`. -/
def linearizedFeasibleDirectionSet
    (problem : IndexedConstraintProblem ι X E I) (xStar : X) : Set X :=
  {d | problem.IsLinearizedFeasibleDirectionAt xStar d}

/-- Membership in `linearizedFeasibleDirectionSet` is exactly the linearized feasibility
predicate. -/
@[simp] theorem mem_linearizedFeasibleDirectionSet_iff
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X) :
    d ∈ problem.linearizedFeasibleDirectionSet xStar ↔
      problem.IsLinearizedFeasibleDirectionAt xStar d :=
  Iff.rfl

/-- Membership in the set of linearized feasible directions is equivalent to feasibility of the
base point, active-constraint differentiability, and the two directional derivative tests. -/
theorem mem_linearizedFeasibleDirectionSet_iff_explicit
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X) :
    d ∈ problem.linearizedFeasibleDirectionSet xStar ↔
      xStar ∈ problem.toMinimizationProblem.feasibleSet ∧
        problem.HasDifferentiableActiveConstraintsAt xStar ∧
          (∀ i ∈ problem.equalityIndices, problem.linearizedConstraintPairing xStar d i = 0) ∧
            ∀ i ∈ problem.activeInequalityIndices xStar,
              0 ≤ problem.linearizedConstraintPairing xStar d i := by
  rw [mem_linearizedFeasibleDirectionSet_iff, isLinearizedFeasibleDirectionAt_iff]

/-- At a feasible point `xStar` where all equality and tight inequality constraints are
differentiable, a positive tangent direction has zero directional derivative for every equality
and nonnegative directional derivative for every tight inequality. -/
theorem posTangentConeAt_subset_linearized
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableActiveConstraintsAt xStar) :
    posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ⊆
      problem.linearizedFeasibleDirectionSet xStar := by
  intro d hd
  have hd_real : d ∈ tangentConeAt ℝ problem.toMinimizationProblem.feasibleSet xStar :=
    tangentConeAt_mono_field hd
  apply (problem.mem_linearizedFeasibleDirectionSet_iff xStar d).2
  refine ⟨hxStar, h_constraints, ?_, ?_⟩
  · intro i hi
    have hi_diff := h_constraints i
      ((Optimization.Constraints.mem_activeConstraintIndices_iff E I problem.constraint xStar i).2
        (Or.inl hi))
    have hzero : Set.EqOn (problem.constraint i) (fun _ : X ↦ (0 : ℝ))
        problem.toMinimizationProblem.feasibleSet := by
      intro x hx
      exact ((problem.mem_feasibleSet_iff x).1 hx).1 i hi
    have hzero_within : HasFDerivWithinAt (problem.constraint i) (0 : X →L[ℝ] ℝ)
        problem.toMinimizationProblem.feasibleSet xStar :=
      (hasFDerivWithinAt_const (0 : ℝ) xStar problem.toMinimizationProblem.feasibleSet).congr
        hzero (hzero hxStar)
    rw [problem.linearizedConstraintPairing_eq]
    simpa using (hi_diff.hasFDerivAt.hasFDerivWithinAt.unique_on hzero_within) hd_real
  · intro i hi
    have hi_tight := (problem.mem_activeInequalityIndices_iff xStar i).1 hi
    have hi_diff := h_constraints i
      ((Optimization.Constraints.mem_activeConstraintIndices_iff E I problem.constraint xStar i).2
        (Or.inr hi_tight))
    have hmin : IsMinOn (problem.constraint i) problem.toMinimizationProblem.feasibleSet xStar := by
      intro x hx
      rw [hi_tight.2]
      exact ((problem.mem_feasibleSet_iff x).1 hx).2 i hi_tight.1
    rw [problem.linearizedConstraintPairing_eq]
    exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hi_diff.hasFDerivAt.hasFDerivWithinAt hd

/-- At a feasible point where every constraint is differentiable, every positive tangent
direction of the feasible set is a linearized feasible direction. -/
theorem posTangentConeAt_subset_linearized_of_differentiable
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar) :
    posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ⊆
      problem.linearizedFeasibleDirectionSet xStar :=
  problem.posTangentConeAt_subset_linearized xStar hxStar
    h_constraints.hasDifferentiableActiveConstraintsAt

/-- At a feasible point where every constraint is differentiable, feasible ray directions lie
in the positive tangent cone, and that cone is contained in the set of linearized feasible
directions. -/
theorem feasibleDirections_subset_posTangentConeAt_and_cone_subset_linearized
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar) :
    feasibleDirections xStar problem.toMinimizationProblem.feasibleSet ⊆
        posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ∧
      posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ⊆
        problem.linearizedFeasibleDirectionSet xStar :=
  ⟨feasibleDirections_subset_posTangentConeAt xStar problem.toMinimizationProblem.feasibleSet,
    problem.posTangentConeAt_subset_linearized_of_differentiable xStar hxStar h_constraints⟩

/-- At a feasible point `xStar` in a proper real normed space, suppose the objective and
every active constraint are differentiable. If the objective's Fréchet derivative is strictly
positive on every nonzero linearized feasible direction, then `xStar` is a strict local
minimizer on the feasible set. -/
theorem isStrictLocalMinOn_of_fderiv_pos_on_linearized [ProperSpace X]
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableActiveConstraintsAt xStar)
    (h_positive : ∀ d ∈ problem.linearizedFeasibleDirectionSet xStar,
      d ≠ 0 → 0 < fderiv ℝ problem.objective xStar d) :
    IsStrictLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar := by
  refine isStrictLocalMinOn_of_fderiv_pos_on_posTangentConeAt hxStar h_objective ?_
  intro d hd hd_nonzero
  exact h_positive d (problem.posTangentConeAt_subset_linearized xStar hxStar h_constraints hd)
    hd_nonzero

/-- At a feasible point `xStar` in a proper real normed space, differentiability of the
objective and all active constraints and strict positivity of the objective's Fréchet derivative
on every nonzero linearized feasible direction give a local minimum on the feasible set. -/
theorem isLocalMinOn_of_fderiv_pos_on_linearized [ProperSpace X]
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableActiveConstraintsAt xStar)
    (h_positive : ∀ d ∈ problem.linearizedFeasibleDirectionSet xStar,
      d ≠ 0 → 0 < fderiv ℝ problem.objective xStar d) :
    IsLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar :=
  (problem.isStrictLocalMinOn_of_fderiv_pos_on_linearized
    xStar hxStar h_objective h_constraints h_positive).isLocalMinOn

/-- Abadie's constraint qualification is the equality of the positive tangent cone of
the feasible set and the set of linearized feasible directions at `xStar`. -/
def AbadieCQAt (problem : IndexedConstraintProblem ι X E I) (xStar : X) : Prop :=
  posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar =
    problem.linearizedFeasibleDirectionSet xStar

/-- Abadie's qualification holds exactly when the positive tangent cone equals the
set of linearized feasible directions. -/
theorem abadieCQAt_iff (problem : IndexedConstraintProblem ι X E I) (xStar : X) :
    problem.AbadieCQAt xStar ↔
      posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar =
        problem.linearizedFeasibleDirectionSet xStar :=
  Iff.rfl

/-- At a local minimizer with differentiable objective and Abadie's qualification,
the objective derivative is nonnegative along every linearized feasible direction. -/
theorem objective_fderiv_nonneg_of_mem_linearized
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X)
    (h_localMin : IsLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_cq : problem.AbadieCQAt xStar)
    (hd : d ∈ problem.linearizedFeasibleDirectionSet xStar) :
    0 ≤ fderiv ℝ problem.objective xStar d := by
  apply h_localMin.hasFDerivWithinAt_nonneg h_objective.hasFDerivAt.hasFDerivWithinAt
  rwa [(problem.abadieCQAt_iff xStar).1 h_cq]

end ReasLib.IndexedConstraintProblem
