/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.AsymmetricTravelingSalesman
public import ReasLib.Optimization.NetworkFlow.Circulation
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# The MTZ formulation of asymmetric traveling salesman

The Miller–Tucker–Zemlin formulation combines binary unit-degree arc
assignments with vertex potentials that increase along selected arcs
away from a distinguished root. The degree equations make the selected
arcs a circulation, and the potential inequalities force every selected
simple circuit to contain the root. A feasible assignment therefore
yields a Hamiltonian tour. The module also describes the attained costs.
-/

public section

universe u w

namespace AsymmetricTravelingSalesmanProblem

variable {V : Type u} {A : Type w}

section Feasibility

variable [Fintype V] [Fintype A]

/-- The Miller-Tucker-Zemlin feasibility constraints for the asymmetric traveling salesman
problem `P` with distinguished root vertex `root`. They consist of unit outgoing degree,
unit incoming degree, the MTZ order inequalities away from `root`, and binary arc variables. -/
@[expose]
def mtzFeasible
    (P : AsymmetricTravelingSalesmanProblem V A) (root : V)
    (x : A → ℝ) (u : V → ℝ) : Prop :=
  (∀ v : V, NetworkFlow.outgoing P.tail x v = 1) ∧
    (∀ v : V, NetworkFlow.incoming P.head x v = 1) ∧
      (∀ a : A, P.tail a ≠ root → P.head a ≠ root →
        u (P.tail a) - u (P.head a) + 1 ≤ (Fintype.card V : ℝ) * (1 - x a)) ∧
        ∀ a : A, x a = 0 ∨ x a = 1

/-- Membership in `P.mtzFeasible root x u` is exactly the conjunction of unit outgoing degree,
unit incoming degree, the MTZ order inequalities away from `root`, and binary arc variables. -/
theorem mtzFeasible_iff
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
    {x : A → ℝ} {u : V → ℝ} :
    P.mtzFeasible root x u ↔
      (∀ v : V, NetworkFlow.outgoing P.tail x v = 1) ∧
        (∀ v : V, NetworkFlow.incoming P.head x v = 1) ∧
          (∀ a : A, P.tail a ≠ root → P.head a ≠ root →
            u (P.tail a) - u (P.head a) + 1 ≤ (Fintype.card V : ℝ) * (1 - x a)) ∧
            ∀ a : A, x a = 0 ∨ x a = 1 := by
  -- The feasibility predicate is already defined by this conjunction.
  rfl

/-- The outgoing-degree equations extracted from `P.mtzFeasible root x u`. -/
theorem mtzFeasible_outgoing_eq_one
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
    {x : A → ℝ} {u : V → ℝ}
    (h_feasible : P.mtzFeasible root x u) (v : V) :
    NetworkFlow.outgoing P.tail x v = 1 := by
  -- Read off the first conjunct of the MTZ feasibility data.
  exact h_feasible.1 v

/-- The incoming-degree equations extracted from `P.mtzFeasible root x u`. -/
theorem mtzFeasible_incoming_eq_one
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
    {x : A → ℝ} {u : V → ℝ}
    (h_feasible : P.mtzFeasible root x u) (v : V) :
    NetworkFlow.incoming P.head x v = 1 := by
  -- Read off the second conjunct of the MTZ feasibility data.
  exact h_feasible.2.1 v

/-- The MTZ order inequalities away from `root` extracted from `P.mtzFeasible root x u`. -/
theorem mtzFeasible_order
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
    {x : A → ℝ} {u : V → ℝ}
    (h_feasible : P.mtzFeasible root x u) (a : A)
    (htail : P.tail a ≠ root) (hhead : P.head a ≠ root) :
    u (P.tail a) - u (P.head a) + 1 ≤ (Fintype.card V : ℝ) * (1 - x a) := by
  -- Read off the third conjunct and apply it to the given arc away from `root`.
  exact h_feasible.2.2.1 a htail hhead

/-- The binary arc-variable conditions extracted from `P.mtzFeasible root x u`. -/
theorem mtzFeasible_binary
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
    {x : A → ℝ} {u : V → ℝ}
    (h_feasible : P.mtzFeasible root x u) (a : A) :
    x a = 0 ∨ x a = 1 := by
  -- Read off the final conjunct of the MTZ feasibility data.
  exact h_feasible.2.2.2 a

open NetworkFlow
open scoped BigOperators

variable {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
variable {x : A → ℝ} {u : V → ℝ}

/-- An MTZ-feasible arc assignment is a nonnegative circulation. Its degree equations
give flow conservation, and its binary coordinates give nonnegativity. -/
theorem mtzFeasible_mem_circulationCone (h_feasible : P.mtzFeasible root x u) :
    x ∈ circulationCone P.tail P.head := by
  rw [mem_circulationCone_iff, isCirculation_iff]
  refine ⟨?_, ?_⟩
  · intro v
    exact (mtzFeasible_incoming_eq_one h_feasible v).trans
      (mtzFeasible_outgoing_eq_one h_feasible v).symm
  · intro a
    rcases mtzFeasible_binary h_feasible a with hxa | hxa <;> simp [hxa]

/-- A simple circuit whose arcs all have value one in an MTZ-feasible assignment
contains the distinguished root. -/
theorem root_mem_circuitVertexSet_of_mtzFeasible
    (h_feasible : P.mtzFeasible root x u) {C : Finset A}
    (hC : IsSimpleCircuit P.tail P.head C) (hx_one : ∀ a ∈ C, x a = 1) :
    root ∈ circuitVertexSet P.tail P.head C := by
  classical
  by_contra hroot
  -- Sum the MTZ inequalities around the circuit and cancel the potential terms.
  have hsum_le : (∑ a ∈ C, (u (P.tail a) - u (P.head a) + 1)) ≤ 0 := by
    calc
      _ ≤ ∑ _a ∈ C, (0 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        have htail : P.tail a ≠ root := fun h ↦
          hroot ((mem_circuitVertexSet_iff P.tail P.head C root).2 ⟨a, ha, Or.inl h⟩)
        have hhead : P.head a ≠ root := fun h ↦
          hroot ((mem_circuitVertexSet_iff P.tail P.head C root).2 ⟨a, ha, Or.inr h⟩)
        simpa [hx_one a ha] using mtzFeasible_order h_feasible a htail hhead
      _ = 0 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hC.sum_tail_eq_sum_head u, sub_self,
    zero_add] at hsum_le
  have hcard_pos : 0 < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hC.nonempty
  exact (not_le_of_gt hcard_pos) (by simpa using hsum_le)

/-- For any distinguished root in a finite asymmetric traveling salesman problem,
an MTZ-feasible arc assignment is the characteristic vector of a Hamiltonian tour. -/
theorem exists_hamiltonianTour_of_mtzFeasible (h_feasible : P.mtzFeasible root x u) :
    ∃ C : Finset A, P.IsHamiltonianTour C ∧ x = circuitCharacteristicVector C := by
  classical
  have hx_mem := mtzFeasible_mem_circulationCone h_feasible
  have hx_ne : x ≠ 0 := by
    intro hx_zero
    have hout := mtzFeasible_outgoing_eq_one h_feasible root
    simp [hx_zero, outgoing_def] at hout
  rcases existsSimpleCircuitSubsetPositiveSupport hx_mem hx_ne with ⟨C, hC, hposC⟩
  have hx_one : ∀ a, 0 < x a → x a = 1 := by
    intro a hpos
    rcases mtzFeasible_binary h_feasible a with hxa | hxa
    · simp [hxa] at hpos
    · exact hxa
  have hx_one_on_C : ∀ a ∈ C, x a = 1 := fun a ha ↦ hx_one a (hposC a ha)
  have hrootC := root_mem_circuitVertexSet_of_mtzFeasible h_feasible hC hx_one_on_C
  -- Removing the extracted circuit preserves conservation and nonnegativity.
  have hx_minus_mem : x - circuitCharacteristicVector C ∈ circulationCone P.tail P.head := by
    have hx_circ := (mem_circulationCone_iff P.tail P.head x).1 hx_mem
    have hC_circ := (mem_circulationCone_iff P.tail P.head (circuitCharacteristicVector C)).1
      (circuitCharacteristicVector_mem_circulationCone hC)
    rw [mem_circulationCone_iff, isCirculation_iff]
    refine ⟨?_, ?_⟩
    · intro v
      calc
        incoming P.head (x - circuitCharacteristicVector C) v =
            incoming P.head x v - incoming P.head (circuitCharacteristicVector C) v := by
          simp only [incoming_def, Pi.sub_apply, Finset.sum_sub_distrib]
        _ = outgoing P.tail x v - outgoing P.tail (circuitCharacteristicVector C) v := by
          rw [hx_circ.flow_conservation v, hC_circ.flow_conservation v]
        _ = outgoing P.tail (x - circuitCharacteristicVector C) v := by
          simp only [outgoing_def, Pi.sub_apply, Finset.sum_sub_distrib]
    · intro a
      by_cases ha : a ∈ C
      · simp [circuitCharacteristicVector_apply, ha, hx_one_on_C a ha]
      · simpa [circuitCharacteristicVector_apply, ha] using hx_circ.nonneg a
  have hx_minus_zero : x - circuitCharacteristicVector C = 0 := by
    by_contra hx_minus_ne
    have hx_minus_circ := (mem_circulationCone_iff P.tail P.head _).1 hx_minus_mem
    rcases existsSimpleCircuitSubsetPositiveSupport hx_minus_mem hx_minus_ne with ⟨D, hD, hposD⟩
    have hrootD : root ∉ circuitVertexSet P.tail P.head D := by
      intro hrootD
      rcases hD.existsUnique_outgoingArc root hrootD with ⟨a, ha, _⟩
      have hle : (x - circuitCharacteristicVector C) a ≤
          outgoing P.tail (x - circuitCharacteristicVector C) root := by
        rw [outgoing_def]
        exact Finset.single_le_sum (fun b _ ↦ hx_minus_circ.nonneg b)
          (mem_outgoingArcs_iff.mpr ha.2)
      -- The removed circuit uses the entire unit outgoing flow at the root.
      have hroot_zero : outgoing P.tail (x - circuitCharacteristicVector C) root = 0 := by
        calc
          _ = outgoing P.tail x root - outgoing P.tail (circuitCharacteristicVector C) root := by
            simp only [outgoing_def, Pi.sub_apply, Finset.sum_sub_distrib]
          _ = 0 := by
            rw [mtzFeasible_outgoing_eq_one h_feasible,
              outgoing_circuitCharacteristicVector_eq_arcCount, (hC.one_in_one_out root hrootC).2]
            simp
      rw [hroot_zero] at hle
      exact (not_le_of_gt (hposD a ha.1)) hle
    have hx_one_on_D : ∀ a ∈ D, x a = 1 := by
      intro a ha
      have ha_not_C : a ∉ C := by
        intro haC
        simpa [circuitCharacteristicVector_apply, haC, hx_one_on_C a haC] using hposD a ha
      exact hx_one a (by simpa [circuitCharacteristicVector_apply, ha_not_C] using hposD a ha)
    exact hrootD (root_mem_circuitVertexSet_of_mtzFeasible h_feasible hD hx_one_on_D)
  have hx_eq_C : x = circuitCharacteristicVector C := sub_eq_zero.mp hx_minus_zero
  refine ⟨C, ofIsSimpleCircuit hC ?_, hx_eq_C⟩
  intro v
  -- The unit outgoing flow forces every vertex to be incident to the extracted circuit.
  have hout := mtzFeasible_outgoing_eq_one h_feasible v
  rw [hx_eq_C, outgoing_circuitCharacteristicVector_eq_arcCount,
    outgoingArcCount_eq_card_filter] at hout
  have hcard : (C.filter fun a ↦ P.tail a = v).card = 1 := by exact_mod_cast hout
  rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
  have hamem : a ∈ C.filter (fun b ↦ P.tail b = v) := ha.symm ▸ Finset.mem_singleton_self a
  exact (mem_circuitVertexSet_iff P.tail P.head C v).2
    ⟨a, (Finset.mem_filter.mp hamem).1, Or.inl (Finset.mem_filter.mp hamem).2⟩

/-- On `Fin n` with `0 < n`, the existence of real MTZ potentials at the zero root
forces the arc assignment to be the characteristic vector of a Hamiltonian tour. -/
theorem exists_hamiltonianTour_of_fin_mtzFeasible
    {n : ℕ} (hpos : 0 < n) (P : AsymmetricTravelingSalesmanProblem (Fin n) A) (x : A → ℝ)
    (h_feasible : ∃ u : Fin n → ℝ, P.mtzFeasible ⟨0, hpos⟩ x u) :
    ∃ C : Finset A, P.IsHamiltonianTour C ∧ x = circuitCharacteristicVector C := by
  rcases h_feasible with ⟨u, hu⟩
  exact exists_hamiltonianTour_of_mtzFeasible hu

end Feasibility

section ObjectiveValues

variable [Fintype V] [Fintype A]

/-- The costs attained by feasible real arc and potential assignments in the
Miller-Tucker-Zemlin formulation of `P` with root vertex `root`. -/
@[expose]
def mtzObjectiveValues
    (P : AsymmetricTravelingSalesmanProblem V A) (root : V) : Set ℝ :=
  {r | ∃ x : A → ℝ, ∃ u : V → ℝ, P.mtzFeasible root x u ∧ P.arcObjective x = r}

/-- A real number `r` belongs to `P.mtzObjectiveValues root` exactly when there are
real arc variables `x` and vertex potentials `u` that satisfy the Miller-Tucker-Zemlin
constraints at `root` and attain cost `P.arcObjective x = r`. -/
theorem mem_mtzObjectiveValues_iff
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V} {r : ℝ} :
    r ∈ P.mtzObjectiveValues root ↔
      ∃ x : A → ℝ, ∃ u : V → ℝ, P.mtzFeasible root x u ∧ P.arcObjective x = r := by
  constructor
  · intro hr
    -- Unfold the set membership once to expose the existential witnesses.
    change ∃ x : A → ℝ, ∃ u : V → ℝ, P.mtzFeasible root x u ∧ P.arcObjective x = r at hr
    exact hr
  · rintro ⟨x, u, h_feasible, h_objective⟩
    -- Package the feasible variables and realized objective value into set membership.
    change ∃ x : A → ℝ, ∃ u : V → ℝ, P.mtzFeasible root x u ∧ P.arcObjective x = r
    exact ⟨x, u, h_feasible, h_objective⟩

/-- A feasible MTZ solution contributes its attained cost to `P.mtzObjectiveValues root`. -/
theorem arcObjective_mem_mtzObjectiveValues
    {P : AsymmetricTravelingSalesmanProblem V A} {root : V}
    {x : A → ℝ} {u : V → ℝ}
    (h_feasible : P.mtzFeasible root x u) :
    P.arcObjective x ∈ P.mtzObjectiveValues root := by
  -- Package the given MTZ-feasible arc and potential variables as witnesses.
  exact ⟨x, u, h_feasible, rfl⟩

end ObjectiveValues

end AsymmetricTravelingSalesmanProblem
