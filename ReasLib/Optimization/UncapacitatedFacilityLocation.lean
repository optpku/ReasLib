/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image
import Mathlib.Tactic.NormNum

/-!
# Uncapacitated facility location

In the simple plant location model, each customer is assigned to exactly one facility.
Assignment and opening variables are binary, and each assignment is bounded by the
opening variable of its facility. The module also describes feasible assignments for
a fixed opening vector.

The disaggregated model uses a separate linking inequality for each customer and facility.
Its objective adds fixed opening costs to demand-weighted service costs.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 2.10.1 and 3.18.
-/

open scoped BigOperators

public section

namespace SimplePlantLocation

/-- The assignment-first binary feasible set for simple plant location. Each customer is
assigned once, and each assignment is bounded by the corresponding opening variable. -/
@[expose] def feasibleSet (m n : ℕ) :
    Set ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) :=
  { p |
      (∀ i, ∑ j, p.1 i j = 1) ∧
      (∀ i j, p.1 i j ≤ p.2 j) ∧
      (∀ i j, p.1 i j = 0 ∨ p.1 i j = 1) ∧
      (∀ j, p.2 j = 0 ∨ p.2 j = 1) }

/-- Membership in the simple plant location feasible set is equivalent to unit row sums,
individual assignment-to-opening bounds, and binary assignment and opening variables. -/
theorem mem_feasibleSet_iff
    {m n : ℕ} {p : (Fin m → Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ feasibleSet m n ↔
      (∀ i, ∑ j, p.1 i j = 1) ∧
      (∀ i j, p.1 i j ≤ p.2 j) ∧
      (∀ i j, p.1 i j = 0 ∨ p.1 i j = 1) ∧
      (∀ j, p.2 j = 0 ∨ p.2 j = 1) := by
  -- This is just the definition of membership in the feasible set.
  rfl

variable {m n : ℕ}

/-- Every assignment variable in a binary feasible point is nonnegative by binarity. -/
theorem assignment_nonneg
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ feasibleSet m n)
    (i : Fin m)
    (j : Fin n) :
    0 ≤ xy.1 i j := by
  rcases (mem_feasibleSet_iff.mp hxy).2.2.1 i j with
    hxyij | hxyij
  · simp [hxyij]
  · simp [hxyij]

/-- The binary assignment matrices feasible with the opening vector fixed to `x`. -/
@[expose] def assignmentsForOpenings
    (x : Fin n → ℝ) : Set (Fin m → Fin n → ℝ) :=
  {y | (y, x) ∈ feasibleSet m n}

/-- An assignment lies in the binary fiber at `x` exactly when the pair `(y, x)` is feasible. -/
theorem mem_assignmentsForOpenings_iff
    (x : Fin n → ℝ)
    {y : Fin m → Fin n → ℝ} :
    y ∈ assignmentsForOpenings x ↔
      (y, x) ∈ feasibleSet m n :=
  Iff.rfl

/-- In a feasible fixed-opening assignment, a customer assigned to facility `j` certifies that
`j` is open, by the linking inequality and the binary restriction on openings. -/
theorem opening_eq_one_of_assignment_eq_one
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : y ∈ assignmentsForOpenings x)
    {i : Fin m}
    {j : Fin n}
    (hij : y i j = 1) :
    x j = 1 := by
  rcases (mem_assignmentsForOpenings_iff x).mp hy with
    ⟨_, hlink, _, hx_binary⟩
  have hle : (1 : ℝ) ≤ x j := by
    simpa [hij] using hlink i j
  rcases hx_binary j with hxj | hxj
  · have hxj' : x j = 0 := by
      simpa using hxj
    rw [hxj'] at hle
    exact False.elim ((not_le_of_gt zero_lt_one) hle)
  · simpa using hxj

/-- In every feasible fixed-opening assignment, each customer row has an entry equal to one. -/
lemma exists_assignment_eq_one
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : y ∈ assignmentsForOpenings x)
    (i : Fin m) :
    ∃ j, y i j = 1 := by
  rcases (mem_assignmentsForOpenings_iff x).mp hy with
    ⟨hrow, _, hbinary, _⟩
  by_contra hnone
  have hallZero : ∀ j, y i j = 0 := by
    intro j
    rcases hbinary i j with hij | hij
    · exact hij
    · exact False.elim (hnone ⟨j, hij⟩)
  have hsumZero : ∑ j, y i j = 0 := by
    simp [hallZero]
  have hrowi := hrow i
  rw [hsumZero] at hrowi
  norm_num at hrowi

end SimplePlantLocation

namespace UncapacitatedFacilityLocation

/-- A disaggregated uncapacitated facility location instance with customer demands, facility
opening costs, and unit service costs. -/
structure Disaggregated (m n : ℕ) where
  demand : Fin m → ℝ
  fixedCost : Fin n → ℝ
  unitServiceCost : Matrix (Fin m) (Fin n) ℝ
  demand_nonneg : ∀ i, 0 ≤ demand i
  fixedCost_nonneg : ∀ j, 0 ≤ fixedCost j
  unitServiceCost_nonneg : ∀ i j, 0 ≤ unitServiceCost i j

namespace Disaggregated

/-- Construct a disaggregated uncapacitated facility location instance from its demand, opening
cost, and unit-service-cost data. -/
def ofData {m n : ℕ} (demand : Fin m → ℝ) (fixedCost : Fin n → ℝ)
    (unitServiceCost : Matrix (Fin m) (Fin n) ℝ)
    (h_demand_nonneg : ∀ i, 0 ≤ demand i)
    (h_fixedCost_nonneg : ∀ j, 0 ≤ fixedCost j)
    (h_unitServiceCost_nonneg : ∀ i j, 0 ≤ unitServiceCost i j) : Disaggregated m n :=
  { demand := demand, fixedCost := fixedCost, unitServiceCost := unitServiceCost
    demand_nonneg := h_demand_nonneg, fixedCost_nonneg := h_fixedCost_nonneg
    unitServiceCost_nonneg := h_unitServiceCost_nonneg }

/-- The feasible opening vectors and assignment matrices `(x, y)` of `P`: every customer is
assigned exactly once, assignments are linked to opened facilities, and both `x` and `y` are
binary. -/
@[expose] def feasibleSet {m n : ℕ} (P : Disaggregated m n) :
    Set ((Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
  let _ := P
  Prod.swap ⁻¹' SimplePlantLocation.feasibleSet m n

/-- Membership in `P.feasibleSet` is exactly the conjunction of the displayed assignment,
linking, and binary constraints. -/
theorem mem_feasibleSet_iff {m n : ℕ} {P : Disaggregated m n}
    {xy : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ} :
    xy ∈ P.feasibleSet ↔
      (∀ i : Fin m, ∑ j : Fin n, xy.2 i j = 1) ∧
      (∀ i : Fin m, ∀ j : Fin n, xy.2 i j ≤ xy.1 j) ∧
      (∀ i : Fin m, ∀ j : Fin n, xy.2 i j = 0 ∨ xy.2 i j = 1) ∧
      (∀ j : Fin n, xy.1 j = 0 ∨ xy.1 j = 1) := by rfl

/-- A feasible disaggregated UFL solution assigns each customer row to exactly one facility. -/
theorem feasible_rowSum_eq_one {m n : ℕ} {P : Disaggregated m n}
    {x : Fin n → ℝ} {y : Matrix (Fin m) (Fin n) ℝ}
    (hxy : (x, y) ∈ P.feasibleSet) (i : Fin m) : ∑ j : Fin n, y i j = 1 :=
  (mem_feasibleSet_iff.mp hxy).1 i

/-- A feasible disaggregated UFL solution satisfies the linking inequalities `y i j ≤ x j`. -/
theorem feasible_assignment_le_open {m n : ℕ} {P : Disaggregated m n}
    {x : Fin n → ℝ} {y : Matrix (Fin m) (Fin n) ℝ}
    (hxy : (x, y) ∈ P.feasibleSet) (i : Fin m) (j : Fin n) : y i j ≤ x j :=
  (mem_feasibleSet_iff.mp hxy).2.1 i j

/-- Every facility-opening variable of a feasible disaggregated UFL solution is binary. -/
theorem feasible_open_binary {m n : ℕ} {P : Disaggregated m n}
    {x : Fin n → ℝ} {y : Matrix (Fin m) (Fin n) ℝ}
    (hxy : (x, y) ∈ P.feasibleSet) (j : Fin n) : x j = 0 ∨ x j = 1 :=
  (mem_feasibleSet_iff.mp hxy).2.2.2 j

/-- Every assignment variable of a feasible disaggregated UFL solution is binary. -/
theorem feasible_assignment_binary {m n : ℕ} {P : Disaggregated m n}
    {x : Fin n → ℝ} {y : Matrix (Fin m) (Fin n) ℝ}
    (hxy : (x, y) ∈ P.feasibleSet) (i : Fin m) (j : Fin n) : y i j = 0 ∨ y i j = 1 :=
  (mem_feasibleSet_iff.mp hxy).2.2.1 i j

/-- The disaggregated UFL objective value of `(x, y)` is the displayed shipping-cost double sum
plus the facility-opening-cost sum. -/
def objectiveValue {m n : ℕ} (P : Disaggregated m n) :
    ((Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ := fun xy ↦
  (∑ i : Fin m, ∑ j : Fin n, P.unitServiceCost i j * P.demand i * xy.2 i j) +
    ∑ j : Fin n, P.fixedCost j * xy.1 j

/-- Unfolding equation for the disaggregated UFL objective of `P`. -/
theorem objectiveValue_def {m n : ℕ} (P : Disaggregated m n)
    (xy : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ) :
    P.objectiveValue xy =
      (∑ i : Fin m, ∑ j : Fin n, P.unitServiceCost i j * P.demand i * xy.2 i j) +
        ∑ j : Fin n, P.fixedCost j * xy.1 j := by rfl

/-- The objective values attained by feasible disaggregated UFL solutions of `P`. -/
def objectiveValues {m n : ℕ} (P : Disaggregated m n) : Set ℝ :=
  P.objectiveValue '' P.feasibleSet

/-- Membership in `P.objectiveValues` means that the value is attained by some feasible choice of
facility-opening variables `x` and assignment variables `y`. -/
theorem mem_objectiveValues_iff_exists_feasible {m n : ℕ} {P : Disaggregated m n} {r : ℝ} :
    r ∈ P.objectiveValues ↔ ∃ x : Fin n → ℝ, ∃ y : Matrix (Fin m) (Fin n) ℝ,
      (x, y) ∈ P.feasibleSet ∧ P.objectiveValue (x, y) = r := by
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hvalue⟩
    exact ⟨x, y, hxy, hvalue⟩
  · rintro ⟨x, y, hxy, hvalue⟩
    exact ⟨(x, y), hxy, hvalue⟩

/-- Membership in the attained objective-value set is equivalent to explicit opening and
assignment witnesses satisfying the disaggregated binary facility-location constraints and
attaining the displayed service and opening cost objective. -/
theorem mem_objectiveValues_iff
    {m n : ℕ}
    {P : Disaggregated m n}
    {r : ℝ} :
    r ∈ P.objectiveValues ↔
      ∃ x : Fin n → ℝ, ∃ y : Matrix (Fin m) (Fin n) ℝ,
        (∀ i : Fin m, ∑ j : Fin n, y i j = 1) ∧
        (∀ i : Fin m, ∀ j : Fin n, y i j ≤ x j) ∧
        (∀ i : Fin m, ∀ j : Fin n, y i j = 0 ∨ y i j = 1) ∧
        (∀ j : Fin n, x j = 0 ∨ x j = 1) ∧
        ((∑ i : Fin m, ∑ j : Fin n, P.unitServiceCost i j * P.demand i * y i j) +
          ∑ j : Fin n, P.fixedCost j * x j = r) := by
  constructor
  · intro hr
    rcases mem_objectiveValues_iff_exists_feasible.mp hr with ⟨x, y, hxy, hvalue⟩
    rcases mem_feasibleSet_iff.mp hxy with ⟨hrow, hlink, hassignBinary, hopenBinary⟩
    have hdisplayed :
        (∑ i : Fin m, ∑ j : Fin n, P.unitServiceCost i j * P.demand i * y i j) +
            ∑ j : Fin n, P.fixedCost j * x j = r := by
      simpa only [objectiveValue_def] using hvalue
    exact ⟨x, y, hrow, hlink, hassignBinary, hopenBinary, hdisplayed⟩
  · rintro ⟨x, y, hrow, hlink, hassignBinary, hopenBinary, hdisplayed⟩
    have hxy : (x, y) ∈ P.feasibleSet :=
      mem_feasibleSet_iff.mpr ⟨hrow, hlink, hassignBinary, hopenBinary⟩
    have hvalue : P.objectiveValue (x, y) = r := by
      simpa only [objectiveValue_def] using hdisplayed
    exact mem_objectiveValues_iff_exists_feasible.mpr ⟨x, y, hxy, hvalue⟩

end Disaggregated
end UncapacitatedFacilityLocation
