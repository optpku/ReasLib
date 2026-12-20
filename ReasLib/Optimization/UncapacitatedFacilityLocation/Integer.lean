/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.UncapacitatedFacilityLocation
public import ReasLib.Optimization.UncapacitatedFacilityLocation.Relaxation
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith

/-!
# Integer facility location and greedy assignment

The integer value is the supremum of assignment profits minus opening costs
over binary feasible pairs. It is expressed in `WithBot ℝ` to include empty
feasible sets. For a fixed opening vector, choosing a highest-profit open
facility for each customer maximizes the objective over feasible assignments
with those openings.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 8.5.
-/

public section

open scoped BigOperators

namespace UncapacitatedFacilityLocation

variable {m n : ℕ}

/-- The integer optimum for assignment profits `c` minus opening costs `f`, taken as a
`WithBot ℝ` supremum to include an empty feasible set. -/
@[expose] noncomputable def integerValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : WithBot ℝ :=
  sSup
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((UncapacitatedFacilityLocation.Relaxation.objective c f xy : ℝ) : WithBot ℝ)) ''
      SimplePlantLocation.feasibleSet m n)

/-- The integer optimum is the supremum of the coerced objective values at binary feasible points. -/
theorem integerValue_eq_sSup
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    integerValue c f =
      sSup
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            ((UncapacitatedFacilityLocation.Relaxation.objective c f xy : ℝ) : WithBot ℝ)) ''
          SimplePlantLocation.feasibleSet m n) :=
  rfl

/-- A greedy assignment is feasible at openings `x`, and each selected facility maximizes
the customer's profit among all open facilities. -/
@[expose] def IsGreedyAssignment
    (c : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ)
    (y : Fin m → Fin n → ℝ) : Prop :=
  y ∈ SimplePlantLocation.assignmentsForOpenings x ∧
    ∀ (i : Fin m) (j k : Fin n), y i j = 1 → x k = 1 → c i k ≤ c i j

/-- Greediness is equivalent to feasibility at the fixed openings and maximal profit in each
customer row among open facilities. -/
theorem isGreedyAssignment_iff
    {c : Fin m → Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → Fin n → ℝ} :
    IsGreedyAssignment c x y ↔
      y ∈ SimplePlantLocation.assignmentsForOpenings x ∧
        ∀ (i : Fin m) (j k : Fin n), y i j = 1 → x k = 1 → c i k ≤ c i j :=
  Iff.rfl

/-- A greedy assignment is feasible with the given opening vector. -/
theorem IsGreedyAssignment.feasible
    {c : Fin m → Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → Fin n → ℝ}
    (hy : IsGreedyAssignment c x y) :
    y ∈ SimplePlantLocation.assignmentsForOpenings x :=
  (isGreedyAssignment_iff.mp hy).1

/-- The profit at facility `k`, if open, is at most the profit at the facility `j`
selected for customer `i` by a greedy assignment. -/
theorem IsGreedyAssignment.maximizing
    {c : Fin m → Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → Fin n → ℝ}
    (hy : IsGreedyAssignment c x y)
    (i : Fin m) (j k : Fin n) (hij : y i j = 1) (hk : x k = 1) :
    c i k ≤ c i j :=
  (isGreedyAssignment_iff.mp hy).2 i j k hij hk

/-- In a greedy feasible assignment, any facility actually used by a customer is open. -/
theorem IsGreedyAssignment.opening_eq_one
    {c : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : IsGreedyAssignment c x y)
    {i : Fin m}
    {j : Fin n}
    (hij : y i j = 1) :
    x j = 1 :=
  SimplePlantLocation.opening_eq_one_of_assignment_eq_one hy.feasible hij

/-- Every binary feasible point is feasible for the LP relaxation, since its binary variables
satisfy the continuous bounds. -/
lemma mem_lpFeasibleSet_of_mem_integer
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ SimplePlantLocation.feasibleSet m n) :
    xy ∈ UncapacitatedFacilityLocation.Relaxation.lpFeasibleSet := by
  rcases (SimplePlantLocation.mem_feasibleSet_iff.mp hxy) with
    ⟨hrow, hlink, _, hxBinary⟩
  -- Repackage the integer constraints into the LP feasibility conditions.
  rw [UncapacitatedFacilityLocation.Relaxation.mem_lpFeasibleSet_iff]
  refine ⟨hrow, ?_, hlink, ?_, ?_⟩
  · intro i j
    exact SimplePlantLocation.assignment_nonneg hxy i j
  · intro j
    rcases hxBinary j with hxj | hxj <;> simp [hxj]
  · intro j
    rcases hxBinary j with hxj | hxj <;> simp [hxj]

/-- If a feasible row `i` assigns its customer to facility `j`, the weighted row objective
equals the single coefficient `c i j`. -/
lemma rowObjective_eq_of_assignment_eq_one
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : y ∈ SimplePlantLocation.assignmentsForOpenings x)
    {i : Fin m}
    {j : Fin n}
    (hij : y i j = 1) :
    ∑ k, c i k * y i k = c i j := by
  rcases (SimplePlantLocation.mem_assignmentsForOpenings_iff x).mp hy with
    ⟨hrow, _, hbinary, _⟩
  have hrowY : ∀ i, ∑ k, y i k = 1 := by
    intro i
    simpa using hrow i
  have hbinaryY : ∀ i j, y i j = 0 ∨ y i j = 1 := by
    intro i j
    simpa using hbinary i j
  have hrestZero : Finset.sum (Finset.univ.erase j) (fun k ↦ y i k) = 0 := by
    have hrowi := hrowY i
    have hjMem : j ∈ Finset.univ := by
      simp
    rw [← Finset.add_sum_erase Finset.univ (y i) hjMem, hij] at hrowi
    linarith
  have hzeroOfNe : ∀ ⦃k : Fin n⦄, k ≠ j → y i k = 0 := by
    intro k hkj
    have hkNonneg : 0 ≤ y i k := by
      rcases hbinaryY i k with hik | hik <;> linarith
    have hkLeRest : y i k ≤ Finset.sum (Finset.univ.erase j) (fun l ↦ y i l) := by
      have hkMem : k ∈ Finset.univ.erase j := by
        simp [hkj]
      exact
        Finset.single_le_sum
          (fun l hl ↦ by
            rcases hbinaryY i l with hil | hil <;> linarith)
          hkMem
    have hkLeZero : y i k ≤ 0 := by
      simpa [hrestZero] using hkLeRest
    linarith
  -- Remove every off-diagonal term in the row sum, leaving only the chosen facility.
  calc
    ∑ k, c i k * y i k = c i j * y i j := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro k hk hkj
        simp [hzeroOfNe hkj]
      · simp
    _ = c i j := by simp [hij]

/-- A greedy feasible assignment maximizes the signed objective over all assignments
feasible with the same opening vector `x`. -/
theorem IsGreedyAssignment.isMaxOnObjective
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : IsGreedyAssignment c x y) :
    IsMaxOn
      (fun y' ↦ Relaxation.objective c f (y', x))
      (SimplePlantLocation.assignmentsForOpenings x)
      y := by
  rw [isMaxOn_iff]
  intro y' hy'
  have hrowLe :
      ∀ i, ∑ j, c i j * y' i j ≤ ∑ j, c i j * y i j := by
    intro i
    obtain ⟨j, hij⟩ :=
      SimplePlantLocation.exists_assignment_eq_one hy.feasible i
    obtain ⟨k, hik⟩ :=
      SimplePlantLocation.exists_assignment_eq_one hy' i
    have hkOpen : x k = 1 :=
      SimplePlantLocation.opening_eq_one_of_assignment_eq_one hy' hik
    -- Compare the unique chosen facilities in the two feasible rows using the greedy rule.
    calc
      ∑ l, c i l * y' i l = c i k :=
        rowObjective_eq_of_assignment_eq_one c hy' hik
      _ ≤ c i j := hy.maximizing i j k hij hkOpen
      _ = ∑ l, c i l * y i l := by
        symm
        exact
          rowObjective_eq_of_assignment_eq_one c hy.feasible hij
  have hassignmentLe :
      ∑ i, ∑ j, c i j * y' i j ≤ ∑ i, ∑ j, c i j * y i j := by
    -- Summing the rowwise inequalities gives the global assignment-profit inequality.
    exact Finset.sum_le_sum fun i _ ↦ hrowLe i
  -- The opening-cost term is constant because the opening vector `x` is fixed.
  calc
    Relaxation.objective c f (y', x) =
        (∑ i, ∑ j, c i j * y' i j) - ∑ j, f j * x j := by
          rw [Relaxation.objective_mk]
    _ ≤ (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j := by
      exact sub_le_sub_right hassignmentLe (∑ j, f j * x j)
    _ = Relaxation.objective c f (y, x) := by
      rw [Relaxation.objective_mk]

end UncapacitatedFacilityLocation
