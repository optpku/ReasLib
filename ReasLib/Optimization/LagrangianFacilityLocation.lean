/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Lagrangian relaxation of facility location

Dualizing the assignment equalities leaves binary opening and assignment
variables with linking constraints. Each open facility can independently serve
every customer with positive multiplier-adjusted profit. The joint optimum
opens precisely those facilities whose total positive adjusted profit exceeds
their opening cost.

For a fixed binary opening vector, the same assignment rule gives a best
response for arbitrary opening costs, since their contribution is constant
over the feasible assignments.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 8.1.1 and 8.5.
-/

open scoped BigOperators

@[expose] public section

section Proposition87

variable {m n : ℕ}

/-- The feasible pairs `(x,y)` in the Lagrangian relaxation obtained by keeping the linking
constraints `y_{ij} ≤ x_j` together with the binary restrictions on `x_j` and `y_{ij}`. -/
def facility_location_lagrangian_relaxation_feasible
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, y i j ≤ x j) ∧
    (∀ i j, y i j = 0 ∨ y i j = 1) ∧
      (∀ j, x j = 0 ∨ x j = 1)

/-- The real-valued objective formed from profits `c`, opening costs `f`, and multipliers `lam`. -/
def facility_location_lagrangian_relaxation_value
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) : ℝ :=
  (∑ i, lam i) + ∑ j, ((∑ i, (c i j - lam i) * y i j) - f j * x j)

/-- The feasible set of the relaxation as pairs `(y, x)`, with assignment component first. -/
def facility_location_lagrangian_relaxation_feasible_set :
    Set ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) :=
  {xy | facility_location_lagrangian_relaxation_feasible xy.2 xy.1}

/-- Membership in the feasible set is equivalent to the pointwise linking inequalities and binary
restrictions expressed by `facility_location_lagrangian_relaxation_feasible`. -/
theorem mem_facility_location_lagrangian_relaxation_feasible_set_iff
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)} :
    xy ∈ facility_location_lagrangian_relaxation_feasible_set ↔
      facility_location_lagrangian_relaxation_feasible xy.2 xy.1 :=
  Iff.rfl

/-- The Lagrangian-relaxation objective as a function on pairs `(y, x)`. -/
def facility_location_lagrangian_relaxation_pair_value
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
  fun xy ↦ facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1

/-- Evaluating `facility_location_lagrangian_relaxation_pair_value c f lam` on `(y, x)` recovers
the original objective formula. -/
theorem facility_location_lagrangian_relaxation_pair_value_mk
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (y : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    facility_location_lagrangian_relaxation_pair_value c f lam (y, x) =
      facility_location_lagrangian_relaxation_value c f lam x y :=
  rfl

/-- The reduced profit `∑_ℓ (c_{ℓj} - λ_ℓ)^+ - f_j` attached to facility `j`. -/
def facility_location_reduced_profit
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (j : Fin n) : ℝ :=
  (∑ i, max (c i j - lam i) 0) - f j

/-- The opening decision `x_j(λ)` from the defining formula. -/
noncomputable def lagrangian_relaxation_open_decision
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    Fin n → ℝ :=
  fun j ↦ if 0 < facility_location_reduced_profit c f lam j then (1 : ℝ) else 0

/-- Evaluating `lagrangian_relaxation_open_decision c f lam` at `j` returns the defining formula for
`x_j(λ)`. -/
theorem lagrangian_relaxation_open_decision_apply
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (j : Fin n) :
    lagrangian_relaxation_open_decision c f lam j =
      if 0 < facility_location_reduced_profit c f lam j then (1 : ℝ) else 0 := rfl

/-- The assignment decision `y_{ij}(λ)` from the defining formula. -/
noncomputable def lagrangian_relaxation_assignment_decision
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j ↦
    if 0 < c i j - lam i ∧ 0 < facility_location_reduced_profit c f lam j then (1 : ℝ) else 0

/-- Evaluation of the assignment decision at `(i,j)` gives one exactly when its coefficient and
the associated reduced profit are both positive, and zero otherwise. -/
theorem lagrangian_relaxation_assignment_decision_apply
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (i : Fin m) (j : Fin n) :
    lagrangian_relaxation_assignment_decision c f lam i j =
      if 0 < c i j - lam i ∧ 0 < facility_location_reduced_profit c f lam j then
        (1 : ℝ)
      else
        0 := rfl

/-- The explicit solution pair `(y(λ), x(λ))`. -/
noncomputable def lagrangian_relaxation_solution
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    : (Fin m → Fin n → ℝ) × (Fin n → ℝ) :=
  (lagrangian_relaxation_assignment_decision c f lam,
    lagrangian_relaxation_open_decision c f lam)

/-- The first component of the explicit solution pair is its assignment decision function. -/
theorem lagrangian_relaxation_solution_assignment
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    (lagrangian_relaxation_solution c f lam).1 =
      lagrangian_relaxation_assignment_decision c f lam :=
  rfl

/-- The second component of the explicit solution pair is its opening decision function. -/
theorem lagrangian_relaxation_solution_open
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    (lagrangian_relaxation_solution c f lam).2 =
      lagrangian_relaxation_open_decision c f lam :=
  rfl

/-- The explicit solution pair satisfies the linking and binary constraints of the Lagrangian relaxation. -/
lemma lagrangian_relaxation_solution_mem_feasible_set
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    lagrangian_relaxation_solution c f lam ∈
      facility_location_lagrangian_relaxation_feasible_set := by
  rw [mem_facility_location_lagrangian_relaxation_feasible_set_iff]
  constructor
  · intro i j
    -- The linking inequality is decided by the reduced-profit and coefficient branches.
    by_cases hj : 0 < facility_location_reduced_profit c f lam j
    · by_cases hij : 0 < c i j - lam i
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          lagrangian_relaxation_open_decision_apply, hj, hij]
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          lagrangian_relaxation_open_decision_apply, hj, hij]
    · by_cases hij : 0 < c i j - lam i
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          lagrangian_relaxation_open_decision_apply, hj, hij]
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          lagrangian_relaxation_open_decision_apply, hj, hij]
  constructor
  · intro i j
    -- Each assignment decision is explicitly `0` or `1`.
    by_cases hij : 0 < c i j - lam i
    · by_cases hj : 0 < facility_location_reduced_profit c f lam j
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          hij, hj]
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          hij, hj]
    · by_cases hj : 0 < facility_location_reduced_profit c f lam j
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          hij, hj]
      · simp [lagrangian_relaxation_solution, lagrangian_relaxation_assignment_decision_apply,
          hij, hj]
  · intro j
    -- Each opening decision is explicitly `0` or `1`.
    by_cases h : 0 < facility_location_reduced_profit c f lam j
    · simp [lagrangian_relaxation_solution, lagrangian_relaxation_open_decision_apply, h]
    · simp [lagrangian_relaxation_solution, lagrangian_relaxation_open_decision_apply, h]

/-- Each feasible column contribution is bounded by the positive part of the reduced profit attached to that facility. -/
lemma column_objective_le_positive_part_reduced_profit
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    {x : Fin n → ℝ} {y : Fin m → Fin n → ℝ}
    (hfeas : facility_location_lagrangian_relaxation_feasible x y) (j : Fin n) :
    ((∑ i, (c i j - lam i) * y i j) - f j * x j) ≤
      max (facility_location_reduced_profit c f lam j) 0 := by
  rcases hfeas with ⟨hlink, hybin, hxbin⟩
  rcases hxbin j with hx0 | hx1
  · -- If `x_j = 0`, the linking inequalities force every assignment in the column to vanish.
    have hy_nonneg : ∀ i, 0 ≤ y i j := by
      intro i
      rcases hybin i j with hy0 | hy1
      · simp [hy0]
      · simp [hy1]
    have hy_zero : ∀ i, y i j = 0 := by
      intro i
      have hy_le : y i j ≤ 0 := by simpa [hx0] using hlink i j
      exact le_antisymm hy_le (hy_nonneg i)
    have hsum_zero : ∑ i, (c i j - lam i) * y i j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [hy_zero i]
    calc
      ((∑ i, (c i j - lam i) * y i j) - f j * x j) = 0 := by
        simp [hsum_zero, hx0]
      _ ≤ max (facility_location_reduced_profit c f lam j) 0 := by
        exact le_max_right _ _
  · -- If `x_j = 1`, each assignment contributes at most the positive part of its coefficient.
    have hterm :
        ∀ i, (c i j - lam i) * y i j ≤ max (c i j - lam i) 0 := by
      intro i
      rcases hybin i j with hy0 | hy1
      · calc
          (c i j - lam i) * y i j = 0 := by simp [hy0]
          _ ≤ max (c i j - lam i) 0 := by
            exact le_max_right _ _
      · by_cases hij : 0 < c i j - lam i
        · have hmax : max (c i j - lam i) 0 = c i j - lam i := max_eq_left (le_of_lt hij)
          have hEq : (c i j - lam i) * y i j = max (c i j - lam i) 0 := by
            calc
              (c i j - lam i) * y i j = c i j - lam i := by simp [hy1]
              _ = max (c i j - lam i) 0 := by rw [hmax]
          rw [hEq]
        · have hle : c i j - lam i ≤ 0 := le_of_not_gt hij
          have hmax : max (c i j - lam i) 0 = 0 := max_eq_right hle
          calc
            (c i j - lam i) * y i j = c i j - lam i := by simp [hy1]
            _ ≤ 0 := hle
            _ = max (c i j - lam i) 0 := by rw [hmax]
    have hsum_le :
        ∑ i, (c i j - lam i) * y i j ≤ ∑ i, max (c i j - lam i) 0 := by
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    calc
      ((∑ i, (c i j - lam i) * y i j) - f j * x j)
          = ((∑ i, (c i j - lam i) * y i j) - f j) := by
            simp [hx1]
      _ ≤ ((∑ i, max (c i j - lam i) 0) - f j) := by
        exact sub_le_sub_right hsum_le _
      _ = facility_location_reduced_profit c f lam j := by
        rw [facility_location_reduced_profit]
      _ ≤ max (facility_location_reduced_profit c f lam j) 0 := by
        exact le_max_left _ _

/-- The explicit column rule attains exactly the positive part of the reduced profit for that facility. -/
lemma solution_column_objective_eq_positive_part_reduced_profit
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) (j : Fin n) :
    ((∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j) -
        f j * lagrangian_relaxation_open_decision c f lam j) =
      max (facility_location_reduced_profit c f lam j) 0 := by
  by_cases hj : 0 < facility_location_reduced_profit c f lam j
  · -- In the profitable branch, the explicit assignments keep exactly the positive coefficients.
    have hsum :
        ∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j =
          ∑ i, max (c i j - lam i) 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hij : 0 < c i j - lam i
      · have hmax : max (c i j - lam i) 0 = c i j - lam i := max_eq_left (le_of_lt hij)
        simp [lagrangian_relaxation_assignment_decision_apply, hj, hij, hmax]
      · have hle : c i j - lam i ≤ 0 := le_of_not_gt hij
        have hmax : max (c i j - lam i) 0 = 0 := max_eq_right hle
        simp [lagrangian_relaxation_assignment_decision_apply, hj, hij, hmax]
    have hmax :
        max (facility_location_reduced_profit c f lam j) 0 =
          facility_location_reduced_profit c f lam j := max_eq_left (le_of_lt hj)
    calc
      ((∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j) -
          f j * lagrangian_relaxation_open_decision c f lam j)
          = (∑ i, max (c i j - lam i) 0) - f j := by
            simp [lagrangian_relaxation_open_decision_apply, hj, hsum]
      _ = facility_location_reduced_profit c f lam j := by
        rw [facility_location_reduced_profit]
      _ = max (facility_location_reduced_profit c f lam j) 0 := by
        rw [hmax]
  · -- In the nonprofitable branch, both the opening and the assignments are zero.
    have hsum_zero :
        ∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [lagrangian_relaxation_assignment_decision_apply, hj]
    have hmax :
        max (facility_location_reduced_profit c f lam j) 0 = 0 := by
      exact max_eq_right (le_of_not_gt hj)
    calc
      ((∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j) -
          f j * lagrangian_relaxation_open_decision c f lam j)
          = 0 := by
            simp [lagrangian_relaxation_open_decision_apply, hj, hsum_zero]
      _ = max (facility_location_reduced_profit c f lam j) 0 := by
        rw [hmax]

/-- The explicit solution is a maximizer of the pair-valued Lagrangian-relaxation objective over the feasible set. -/
lemma lagrangian_relaxation_solution_isMaxOn
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    IsMaxOn
      (facility_location_lagrangian_relaxation_pair_value c f lam)
      facility_location_lagrangian_relaxation_feasible_set
      (lagrangian_relaxation_solution c f lam) := by
  rw [isMaxOn_iff]
  intro xy hxy
  rcases xy with ⟨y, x⟩
  rw [mem_facility_location_lagrangian_relaxation_feasible_set_iff] at hxy
  have hcolumn :
      ∑ j, ((∑ i, (c i j - lam i) * y i j) - f j * x j) ≤
        ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
    -- Sum the columnwise upper bounds over all facilities.
    exact Finset.sum_le_sum fun j _ ↦
      column_objective_le_positive_part_reduced_profit c f lam hxy j
  have hsolution :
      ∑ j, ((∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j) -
        f j * lagrangian_relaxation_open_decision c f lam j) =
        ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
    -- The explicit solution realizes the positive part in every column.
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact solution_column_objective_eq_positive_part_reduced_profit c f lam j
  -- Assemble the constant term and the column bounds into the `IsMaxOn` inequality.
  calc
    facility_location_lagrangian_relaxation_pair_value c f lam (y, x) =
        (∑ i, lam i) + ∑ j, ((∑ i, (c i j - lam i) * y i j) - f j * x j) := by
          rfl
    _ ≤ (∑ i, lam i) + ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
      simpa using add_le_add_left hcolumn (∑ i, lam i)
    _ = (∑ i, lam i) + ∑ j,
          ((∑ i, (c i j - lam i) * lagrangian_relaxation_assignment_decision c f lam i j) -
            f j * lagrangian_relaxation_open_decision c f lam j) := by
              rw [← hsolution]
    _ = facility_location_lagrangian_relaxation_pair_value c f lam
          (lagrangian_relaxation_solution c f lam) := by
            rfl

/-- The explicit solution is feasible and maximizes the objective, with coordinatewise rules
`y_{ij}(λ) = 1` iff `c_{ij} - λ_i > 0` and
`∑_ℓ (c_{ℓj} - λ_ℓ)^+ - f_j > 0`, and `x_j(λ) = 1` iff
`∑_ℓ (c_{ℓj} - λ_ℓ)^+ - f_j > 0`; otherwise the corresponding coordinate is `0`. -/
theorem proposition_8_7_optimal_lagrangian_relaxation_solution
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    lagrangian_relaxation_solution c f lam ∈
        facility_location_lagrangian_relaxation_feasible_set ∧
      IsMaxOn
        (facility_location_lagrangian_relaxation_pair_value c f lam)
        facility_location_lagrangian_relaxation_feasible_set
        (lagrangian_relaxation_solution c f lam) := by
  constructor
  · -- The explicit formulas satisfy the constraints of the relaxation.
    exact lagrangian_relaxation_solution_mem_feasible_set c f lam
  · -- The columnwise decomposition proves the explicit pair is optimal.
    exact lagrangian_relaxation_solution_isMaxOn c f lam

end Proposition87

namespace LagrangianFacilityLocation

variable {m n : ℕ}

/-- The assignment best response to a fixed opening vector `x` takes its value from `x j`
when the adjusted coefficient `c i j - lam i` is positive, and is zero otherwise. -/
noncomputable def assignmentBestResponse
    (c : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j ↦ if 0 < c i j - lam i then x j else 0

/-- At `(i, j)`, the assignment best response equals `x j` if `c i j - lam i` is positive
and zero otherwise. -/
theorem assignmentBestResponse_apply
    (c : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    assignmentBestResponse c lam x i j =
      if 0 < c i j - lam i then x j else 0 := rfl

/-- A fixed opening vector `x` admits a feasible assignment in the Lagrangian relaxation
if and only if every entry of `x` is binary. -/
theorem exists_feasible_assignment_iff
    (x : Fin n → ℝ) :
    (∃ y : Fin m → Fin n → ℝ, facility_location_lagrangian_relaxation_feasible x y) ↔
      ∀ j, x j = 0 ∨ x j = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    exact hy.2.2
  · intro hx
    refine ⟨fun _ _ ↦ 0, ?_⟩
    refine ⟨?_, ?_, hx⟩
    · intro i j
      rcases hx j with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro i j
      left
      rfl

/-- For a binary opening vector `x`, the assignment best response satisfies the linking
and binary constraints of the Lagrangian relaxation. -/
lemma assignmentBestResponse_feasible
    (c : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    facility_location_lagrangian_relaxation_feasible x
      (assignmentBestResponse c lam x) := by
  constructor
  · intro i j
    -- The best response in each entry is either `x_j` or `0`, both of which stay below `x_j`.
    by_cases hij : 0 < c i j - lam i
    · simp [assignmentBestResponse_apply, hij]
    · rcases hx j with h0 | h1
      · simp [assignmentBestResponse_apply, hij, h0]
      · simp [assignmentBestResponse_apply, hij, h1]
  constructor
  · intro i j
    -- Each assignment coordinate is explicitly one of the binary opening values or `0`.
    by_cases hij : 0 < c i j - lam i
    · rcases hx j with h0 | h1
      · simp [assignmentBestResponse_apply, hij, h0]
      · simp [assignmentBestResponse_apply, hij, h1]
    · simp [assignmentBestResponse_apply, hij]
  · exact hx

/-- For a feasible assignment `y` at opening vector `x`, the assignment objective in
column `j` is bounded above by `x j` times the sum of the positive parts of the
adjusted coefficients in that column. -/
lemma assignmentColumnValue_le
    (c : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    {x : Fin n → ℝ} {y : Fin m → Fin n → ℝ}
    (hfeas : facility_location_lagrangian_relaxation_feasible x y) (j : Fin n) :
    ∑ i, (c i j - lam i) * y i j ≤ x j * ∑ i, max (c i j - lam i) 0 := by
  rcases hfeas with ⟨hlink, hybin, hxbin⟩
  rcases hxbin j with hx0 | hx1
  · -- Closed facilities force every assignment in the column to vanish.
    have hy_nonneg : ∀ i, 0 ≤ y i j := by
      intro i
      rcases hybin i j with hy0 | hy1
      · simp [hy0]
      · simp [hy1]
    have hy_zero : ∀ i, y i j = 0 := by
      intro i
      have hy_le : y i j ≤ 0 := by simpa [hx0] using hlink i j
      exact le_antisymm hy_le (hy_nonneg i)
    have hsum_zero : ∑ i, (c i j - lam i) * y i j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [hy_zero i]
    simp [hx0, hsum_zero]
  · -- For an open facility, bound each assignment contribution by its positive part.
    have hterm :
        ∀ i, (c i j - lam i) * y i j ≤ max (c i j - lam i) 0 := by
      intro i
      rcases hybin i j with hy0 | hy1
      · calc
          (c i j - lam i) * y i j = 0 := by simp [hy0]
          _ ≤ max (c i j - lam i) 0 := by
            exact le_max_right _ _
      · by_cases hij : 0 < c i j - lam i
        · have hmax : max (c i j - lam i) 0 = c i j - lam i := max_eq_left (le_of_lt hij)
          simp [hy1, hmax]
        · have hle : c i j - lam i ≤ 0 := le_of_not_gt hij
          have hmax : max (c i j - lam i) 0 = 0 := max_eq_right hle
          calc
            (c i j - lam i) * y i j = c i j - lam i := by simp [hy1]
            _ ≤ 0 := hle
            _ = max (c i j - lam i) 0 := by rw [hmax]
    have hsum_le :
        ∑ i, (c i j - lam i) * y i j ≤ ∑ i, max (c i j - lam i) 0 := by
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    simpa [hx1] using hsum_le

/-- For a binary opening vector `x`, the assignment best response attains in column `j`
the sum of the positive parts of the adjusted coefficients scaled by `x j`. -/
lemma assignmentBestResponse_columnValue
    (c : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) (j : Fin n) :
    ∑ i, (c i j - lam i) * assignmentBestResponse c lam x i j =
      x j * ∑ i, max (c i j - lam i) 0 := by
  rcases hx j with hx0 | hx1
  · -- If `x_j = 0`, the best-response column is identically zero.
    have hsum_zero :
        ∑ i, (c i j - lam i) * assignmentBestResponse c lam x i j =
          0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      by_cases hij : 0 < c i j - lam i
      · simp [assignmentBestResponse_apply, hij, hx0]
      · simp [assignmentBestResponse_apply, hij]
    simp [hx0, hsum_zero]
  · -- If `x_j = 1`, the best response keeps exactly the positive coefficients.
    have hsum_eq :
        ∑ i, (c i j - lam i) * assignmentBestResponse c lam x i j =
          ∑ i, max (c i j - lam i) 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hij : 0 < c i j - lam i
      · have hmax : max (c i j - lam i) 0 = c i j - lam i := max_eq_left (le_of_lt hij)
        simp [assignmentBestResponse_apply, hij, hx1, hmax]
      · have hle : c i j - lam i ≤ 0 := le_of_not_gt hij
        have hmax : max (c i j - lam i) 0 = 0 := max_eq_right hle
        simp [assignmentBestResponse_apply, hij, hmax]
    calc
      ∑ i, (c i j - lam i) * assignmentBestResponse c lam x i j =
          ∑ i, max (c i j - lam i) 0 := hsum_eq
      _ = x j * ∑ i, max (c i j - lam i) 0 := by simp [hx1]

/-- At fixed openings `x`, the full Lagrangian objective equals the zero-opening-cost
objective minus the opening cost `∑ j, f j * x j`, which is constant in `y`. -/
lemma value_eq_zeroCost_sub_openingCost
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) :
    facility_location_lagrangian_relaxation_value c f lam x y =
      facility_location_lagrangian_relaxation_value c 0 lam x y - ∑ j, f j * x j := by
  -- Expand the objective once, separate the penalty sum, and normalize the arithmetic.
  calc
    facility_location_lagrangian_relaxation_value c f lam x y =
        (∑ i, lam i) +
          ((∑ j, ∑ i, (c i j - lam i) * y i j) - ∑ j, f j * x j) := by
            simp [facility_location_lagrangian_relaxation_value, Finset.sum_sub_distrib]
    _ = facility_location_lagrangian_relaxation_value c 0 lam x y - ∑ j, f j * x j := by
      simp [facility_location_lagrangian_relaxation_value, sub_eq_add_neg, add_assoc]

/-- For a fixed binary opening vector `x`, the assignment best response is feasible and
maximizes the Lagrangian objective with zero opening costs over all feasible
assignments at `x`. -/
theorem assignmentBestResponse_optimal_zeroCost
    (c : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    (x : Fin n → ℝ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    facility_location_lagrangian_relaxation_feasible x
        (assignmentBestResponse c lam x) ∧
      IsMaxOn
        (facility_location_lagrangian_relaxation_value c 0 lam x)
        {y | facility_location_lagrangian_relaxation_feasible x y}
        (assignmentBestResponse c lam x) := by
  constructor
  · -- First establish that the candidate assignment is feasible for the fixed opening vector.
    exact assignmentBestResponse_feasible c lam x hx
  · -- Then maximize the `f = 0` objective by summing the sharp column bounds.
    rw [isMaxOn_iff]
    intro y hy
    have hcolumn :
        ∑ j, ∑ i, (c i j - lam i) * y i j ≤
          ∑ j, x j * ∑ i, max (c i j - lam i) 0 := by
      exact Finset.sum_le_sum fun j _ ↦ assignmentColumnValue_le c lam hy j
    have hbest :
        ∑ j, ∑ i,
            (c i j - lam i) *
              assignmentBestResponse c lam x i j =
          ∑ j, x j * ∑ i, max (c i j - lam i) 0 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact assignmentBestResponse_columnValue c lam x hx j
    calc
      facility_location_lagrangian_relaxation_value c 0 lam x y =
          (∑ i, lam i) + ∑ j, ∑ i, (c i j - lam i) * y i j := by
            simp [facility_location_lagrangian_relaxation_value]
      _ ≤ (∑ i, lam i) + ∑ j, x j * ∑ i, max (c i j - lam i) 0 := by
        simpa using add_le_add_left hcolumn (∑ i, lam i)
      _ = (∑ i, lam i) + ∑ j, ∑ i,
            (c i j - lam i) *
              assignmentBestResponse c lam x i j := by
                rw [← hbest]
      _ = facility_location_lagrangian_relaxation_value c 0 lam x
            (assignmentBestResponse c lam x) := by
              simp [facility_location_lagrangian_relaxation_value]

/-- For a fixed binary opening vector `x` and arbitrary opening costs `f`, the assignment
best response is feasible and maximizes the full Lagrangian objective over all
feasible assignments at `x`. The opening cost contributes a constant shift in `y`. -/
theorem assignmentBestResponse_optimal
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ)
    (x : Fin n → ℝ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    facility_location_lagrangian_relaxation_feasible x
        (assignmentBestResponse c lam x) ∧
      IsMaxOn
        (facility_location_lagrangian_relaxation_value c f lam x)
        {y | facility_location_lagrangian_relaxation_feasible x y}
        (assignmentBestResponse c lam x) := by
  rcases assignmentBestResponse_optimal_zeroCost c lam x hx with
    ⟨hfeas, hmaxZero⟩
  constructor
  · -- Feasibility is identical for the full objective because the constraints do not involve `f`.
    exact hfeas
  · -- Transport the zero-opening-cost optimum across the constant penalty shift.
    rw [isMaxOn_iff] at hmaxZero ⊢
    intro y hy
    have hzero :
        facility_location_lagrangian_relaxation_value c 0 lam x y ≤
          facility_location_lagrangian_relaxation_value c 0 lam x
            (assignmentBestResponse c lam x) :=
      hmaxZero y hy
    calc
      facility_location_lagrangian_relaxation_value c f lam x y =
          facility_location_lagrangian_relaxation_value c 0 lam x y - ∑ j, f j * x j :=
            value_eq_zeroCost_sub_openingCost c f lam x y
      _ ≤ facility_location_lagrangian_relaxation_value c 0 lam x
            (assignmentBestResponse c lam x) -
          ∑ j, f j * x j := by
            exact sub_le_sub_right hzero (∑ j, f j * x j)
      _ = facility_location_lagrangian_relaxation_value c f lam x
            (assignmentBestResponse c lam x) := by
              symm
              exact value_eq_zeroCost_sub_openingCost c f lam x
                (assignmentBestResponse c lam x)

/-- At the opening vector selected by the reduced-profit rule, the assignment best response
coincides with the explicit assignment decision for the joint Lagrangian relaxation. -/
theorem assignmentBestResponse_openDecision
    (c : Fin m → Fin n → ℝ) (f : Fin n → ℝ) (lam : Fin m → ℝ) :
    assignmentBestResponse c lam
        (lagrangian_relaxation_open_decision c f lam) =
      lagrangian_relaxation_assignment_decision c f lam := by
  funext i j
  by_cases hij : 0 < c i j - lam i <;>
    by_cases hj : 0 < facility_location_reduced_profit c f lam j <;>
      simp [assignmentBestResponse,
        lagrangian_relaxation_open_decision, lagrangian_relaxation_assignment_decision, hij, hj]

end LagrangianFacilityLocation
