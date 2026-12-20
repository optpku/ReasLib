/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Operations
public import ReasLib.Optimization.IntegerProgramming.Knapsack
public import ReasLib.Optimization.IntegerProgramming.PureIntegerLinearProgram

/-!
# Integer knapsack problems

An integer knapsack problem has positive item weights, a real capacity, and
a linear objective. Its feasible vectors have nonnegative integer
coordinates and total weight at most the capacity. The module defines the
set of attainable objective values and shows that casting feasible vectors
to reals gives the feasible points of the corresponding one-row pure
integer linear program.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.1.
-/

open scoped BigOperators Matrix

@[expose] public section

/-- An integer knapsack problem with positive weights and arbitrary real capacity and objective
coefficients. -/
structure KnapsackProblem (n : ℕ) where
  weight : Fin n → ℝ
  capacity : ℝ
  objectiveCoeff : Fin n → ℝ
  weight_pos : ∀ i : Fin n, 0 < weight i

namespace KnapsackProblem

/-- Construct a knapsack problem from its weight vector, capacity, objective coefficients, and
positivity hypothesis. -/
def ofData
    {n : ℕ}
    (weight : Fin n → ℝ)
    (capacity : ℝ)
    (objectiveCoeff : Fin n → ℝ)
    (weight_pos : ∀ i : Fin n, 0 < weight i) :
    KnapsackProblem n :=
  { weight := weight
    capacity := capacity
    objectiveCoeff := objectiveCoeff
    weight_pos := weight_pos }

/-- The feasible integer vectors of `P`, cut out by the nonnegativity and knapsack-capacity
constraints. -/
def feasibleSet
    {n : ℕ}
    (P : KnapsackProblem n) : Set (Fin n → ℤ) :=
  integer_knapsack_set P.weight P.capacity

/-- Membership in `P.feasibleSet` is exactly the displayed nonnegativity and knapsack-capacity
constraints. -/
theorem mem_feasibleSet_iff
    {n : ℕ}
    {P : KnapsackProblem n}
    {x : Fin n → ℤ} :
    x ∈ P.feasibleSet ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, P.weight i * (x i : ℝ) ≤ P.capacity := by
  exact mem_integer_knapsack_set_iff P.weight P.capacity x

/-- A feasible integer vector for `P` is coordinatewise nonnegative. -/
theorem feasible_nonneg
    {n : ℕ}
    {P : KnapsackProblem n}
    {x : Fin n → ℤ}
    (hx : x ∈ P.feasibleSet)
    (i : Fin n) :
    0 ≤ x i := by
  -- Project the coordinatewise nonnegativity constraint from feasibility.
  exact (mem_feasibleSet_iff.mp hx).1 i

/-- A feasible integer vector for `P` satisfies the weighted-sum capacity inequality. -/
theorem feasible_weightedSum_le
    {n : ℕ}
    {P : KnapsackProblem n}
    {x : Fin n → ℤ}
    (hx : x ∈ P.feasibleSet) :
    ∑ i : Fin n, P.weight i * (x i : ℝ) ≤ P.capacity := by
  -- Project the capacity constraint from feasibility.
  exact (mem_feasibleSet_iff.mp hx).2

/-- The objective value of the integer vector `x` for the knapsack problem `P`. -/
def objectiveValue
    {n : ℕ}
    (P : KnapsackProblem n)
    (x : Fin n → ℤ) : ℝ :=
  P.objectiveCoeff ⬝ᵥ (fun i ↦ (x i : ℝ))

/-- Unfolding equation for `P.objectiveValue`. -/
theorem objectiveValue_def
    {n : ℕ}
    (P : KnapsackProblem n)
    (x : Fin n → ℤ) :
    P.objectiveValue x =
      ∑ i : Fin n, P.objectiveCoeff i * (x i : ℝ) := by
  -- This is the defining equation for the objective value.
  rfl

/-- The objective values attained by feasible integer vectors of the knapsack problem `P`. -/
def objectiveValues
    {n : ℕ}
    (P : KnapsackProblem n) : Set ℝ :=
  P.objectiveValue '' P.feasibleSet

/-- Membership in `P.objectiveValues` is equivalent to the existence of a feasible integer vector
attaining that value. -/
theorem mem_objectiveValues_iff_exists_feasible
    {n : ℕ}
    {P : KnapsackProblem n}
    {r : ℝ} :
    r ∈ P.objectiveValues ↔
      ∃ x : Fin n → ℤ, x ∈ P.feasibleSet ∧ P.objectiveValue x = r := by
  exact Set.mem_image P.objectiveValue P.feasibleSet r

/-- The set `P.objectiveValues` consists of the real values attained by feasible integer vectors
of the knapsack problem `P`. -/
lemma objectiveValues_eq_setOf_exists_feasible
    {n : ℕ}
    (P : KnapsackProblem n) :
    P.objectiveValues =
      {r : ℝ | ∃ x : Fin n → ℤ, x ∈ P.feasibleSet ∧ P.objectiveValue x = r} := by
  -- Extensionality reduces the set equality to the membership characterization.
  ext r
  exact mem_objectiveValues_iff_exists_feasible

/-- Every feasible integer vector of `P` contributes its objective value to `P.objectiveValues`. -/
theorem objectiveValue_mem_objectiveValues
    {n : ℕ}
    {P : KnapsackProblem n}
    {x : Fin n → ℤ}
    (hx : x ∈ P.feasibleSet) :
    P.objectiveValue x ∈ P.objectiveValues := by
  exact Set.mem_image_of_mem P.objectiveValue hx

/-- View a knapsack problem as the corresponding one-row pure integer linear program. -/
def toPureIntegerLinearProgram
    {n : ℕ}
    (P : KnapsackProblem n) :
    PureIntegerLinearProgram 1 n :=
  PureIntegerLinearProgram.ofCoefficients
    P.objectiveCoeff
    (fun _ i ↦ P.weight i)
    (fun _ ↦ P.capacity)

/-- Casting an integer vector to `ℝ` identifies `P.feasibleSet` with the feasible set of
`P.toPureIntegerLinearProgram`. -/
theorem mem_toPureIntegerLinearProgram_feasibleSet_iff
    {n : ℕ}
    {P : KnapsackProblem n}
    {x : Fin n → ℤ} :
    (fun i ↦ (x i : ℝ)) ∈ P.toPureIntegerLinearProgram.feasibleSet ↔ x ∈ P.feasibleSet := by
  -- Expand the one-row program: its matrix inequality is the knapsack capacity constraint,
  -- while nonnegativity and integrality follow coordinatewise from the integer vector.
  rw [PureIntegerLinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff]
  constructor
  · rintro ⟨hcapacity, hnonneg, _⟩
    refine ⟨?_, ?_⟩
    · intro i
      simpa only [Pi.zero_apply, Int.cast_nonneg_iff] using hnonneg i
    · simpa [toPureIntegerLinearProgram, PureIntegerLinearProgram.ofCoefficients,
        Matrix.mulVec, dotProduct] using hcapacity (0 : Fin 1)
  · rintro ⟨hnonneg, hcapacity⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa [toPureIntegerLinearProgram, PureIntegerLinearProgram.ofCoefficients,
        Matrix.mulVec, dotProduct] using hcapacity
    · intro i
      simpa only [Pi.zero_apply, Int.cast_nonneg_iff] using hnonneg i
    · intro i
      exact ⟨x i, rfl⟩

end KnapsackProblem
