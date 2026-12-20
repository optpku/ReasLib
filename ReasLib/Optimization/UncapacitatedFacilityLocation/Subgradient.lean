/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.UncapacitatedFacilityLocation.Integer
public import ReasLib.Optimization.UncapacitatedFacilityLocation.Lagrangian
public import ReasLib.Optimization.Algorithms.Subgradient.Iteration

/-!
# Assignment subgradients for facility location

Dualizing each customer's assignment equation gives a subgradient component
equal to one minus that customer's total Lagrangian assignment. A multiplier
step subtracts the step size times this residual vector.

A greedy feasible assignment at the resulting Lagrangian openings gives a
lower bound on the binary optimum. The module gives an optimality criterion
when a feasible value reaches a Lagrangian upper bound.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 8.5.
-/

public section

open scoped BigOperators

namespace UncapacitatedFacilityLocation.Relaxation

variable {m n : ℕ}

/-- The subgradient residual of the assignment equations, evaluated at the Lagrangian
assignment decision for multipliers `lam`. -/
@[expose] noncomputable def assignmentSubgradient
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ 1 - ∑ j, lagrangian_relaxation_assignment_decision c f lam i j

/-- At customer `i`, the assignment subgradient is one minus the sum of the Lagrangian
assignment variables in that row. -/
theorem assignmentSubgradient_apply
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    (i : Fin m) :
    assignmentSubgradient c f lam i =
      1 - ∑ j, lagrangian_relaxation_assignment_decision c f lam i j :=
  rfl

/-- The assignment subgradient at `lam` is the residual of the Lagrangian assignment decision.
One multiplier step subtracts `step` times that residual from `lam`, coordinatewise. -/
theorem assignmentSubgradient_step_eq
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    (step : ℝ) :
    assignmentSubgradient c f lam =
      (fun i ↦ 1 - ∑ j, lagrangian_relaxation_assignment_decision c f lam i j) ∧
      subgradient_step lam (assignmentSubgradient c f lam) step =
        (fun i ↦
          lam i - step * (1 - ∑ j, lagrangian_relaxation_assignment_decision c f lam i j)) := by
  constructor <;> ext i <;> rfl

/-- A greedy assignment for the Lagrangian opening decision is feasible at those openings
and maximizes the original signed objective over the assignments feasible there. -/
theorem greedy_lagrangianOpening_isMaxOn
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    (y : Fin m → Fin n → ℝ)
    (hy :
      IsGreedyAssignment
        c
        (lagrangian_relaxation_open_decision c f lam)
        y) :
    y ∈
        SimplePlantLocation.assignmentsForOpenings
          (lagrangian_relaxation_open_decision c f lam) ∧
      IsMaxOn
        (fun y' ↦
          objective c f
            (y', lagrangian_relaxation_open_decision c f lam))
        (SimplePlantLocation.assignmentsForOpenings
          (lagrangian_relaxation_open_decision c f lam))
        y := by
  constructor
  · -- The greedy assignment hypothesis already carries feasibility for the fixed openings.
    exact hy.feasible
  · -- Reuse the generic fixed-opening optimality statement at `x = x(λ)`.
    simpa using hy.isMaxOnObjective (f := f)

/-- For a greedy assignment at the Lagrangian opening decision, the signed objective value
is a lower bound on the binary optimum. -/
theorem greedy_lagrangianOpening_le_integerValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    (y : Fin m → Fin n → ℝ)
    (hy :
      IsGreedyAssignment
        c
        (lagrangian_relaxation_open_decision c f lam)
        y) :
    ((objective c f
        (y, lagrangian_relaxation_open_decision c f lam) : ℝ) : WithBot ℝ) ≤
      UncapacitatedFacilityLocation.integerValue c f := by
  let x := lagrangian_relaxation_open_decision c f lam
  have hxyMem : (y, x) ∈ SimplePlantLocation.feasibleSet m n := by
    exact (SimplePlantLocation.mem_assignmentsForOpenings_iff x).mp hy.feasible
  have hIntegerBdd :
      BddAbove
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            ((objective c f xy : ℝ) : WithBot ℝ)) ''
          SimplePlantLocation.feasibleSet m n) := by
    rcases lpObjectiveImage_bddAbove (m := m) (n := n) c f with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rintro _ ⟨xy, hxy, rfl⟩
    -- Restrict the LP upper bound to the integer-feasible subset.
    exact
      hu
        ⟨xy,
          UncapacitatedFacilityLocation.mem_lpFeasibleSet_of_mem_integer hxy,
          rfl⟩
  -- Insert the current feasible integer point into the supremum defining the integer optimum.
  rw [UncapacitatedFacilityLocation.integerValue_eq_sSup]
  exact le_csSup hIntegerBdd ⟨(y, x), hxyMem, rfl⟩

/-- A candidate objective at the Lagrangian opening decision equals the binary optimum if
it is a lower bound on that optimum and reaches a Lagrangian upper bound on it. -/
theorem objective_eq_integerValue_of_lagrangian_le
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    (y : Fin m → Fin n → ℝ)
    (hlower :
      ((objective c f
          (y, lagrangian_relaxation_open_decision c f lam) : ℝ) : WithBot ℝ) ≤
        UncapacitatedFacilityLocation.integerValue c f)
    (hupper :
      UncapacitatedFacilityLocation.integerValue c f ≤
        ((lagrangianValue c f lam : ℝ) : WithBot ℝ))
    (hstop :
      ((lagrangianValue c f lam : ℝ) : WithBot ℝ) ≤
        ((objective c f
            (y, lagrangian_relaxation_open_decision c f lam) : ℝ) : WithBot ℝ)) :
    ((objective c f
        (y, lagrangian_relaxation_open_decision c f lam) : ℝ) : WithBot ℝ) =
      UncapacitatedFacilityLocation.integerValue c f := by
  apply le_antisymm
  · exact hlower
  · exact le_trans hupper hstop

end UncapacitatedFacilityLocation.Relaxation
