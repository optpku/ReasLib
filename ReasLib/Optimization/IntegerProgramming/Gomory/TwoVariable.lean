/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.LinearProgramming
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gomory cuts for a two-variable integer program

This example compares the Gomory mixed-integer cut `5 x₁ + 2 x₂ ≤ 11` with the
fractional cut `x₂ ≤ 3` from the same tableau row. The first mixed-integer cut
implies the fractional cut on the original relaxation and removes its fractional
optimum `(1.3, 3.3)`. Together with `3 x₁ + x₂ ≤ 6` it bounds the objective
`5.5 x₁ + 2.1 x₂` by `59 / 5`, attained at the integer-feasible point `(1, 3)`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.3.
-/

open scoped Matrix

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming.GomoryTwoVariable

/-- The objective coefficient vector `(5.5, 2.1)` of the two-variable pure integer program. -/
noncomputable def objectiveCoefficients : Fin 2 → ℝ :=
  ![((11 : ℝ) / 2), ((21 : ℝ) / 10)]

/-- The objective `z = 5.5 x₁ + 2.1 x₂` of the two-variable pure integer program. -/
noncomputable def objective (x : Fin 2 → ℝ) : ℝ :=
  objectiveCoefficients ⬝ᵥ x

/-- The matrix encoding the four inequalities of the two-variable LP relaxation:
`-x₁ ≤ 0`, `-x₂ ≤ 0`, `-x₁ + x₂ ≤ 2`, and `8 x₁ + 2 x₂ ≤ 17`. -/
def constraintMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![-(1 : ℝ), 0;
    0, -(1 : ℝ);
    -(1 : ℝ), 1;
    8, 2]

/-- The right-hand side vector `(0, 0, 2, 17)` of the two-variable LP relaxation. -/
def constraintRhs : Fin 4 → ℝ :=
  ![(0 : ℝ), 0, 2, 17]

/-- The index set of integral coordinates, consisting of both variables. -/
def integerIndices : Finset (Fin 2) :=
  Finset.univ

/-- The linear programming relaxation defined by the four rows of the constraint matrix. -/
def relaxation : Set (Fin 2 → ℝ) :=
  primal_feasible_region constraintMatrix constraintRhs

/-- Membership in `relaxation` is exactly the explicit nonnegativity and
constraint system of the original relaxation. -/
theorem mem_relaxation_iff
    {x : Fin 2 → ℝ} :
    x ∈ relaxation ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ -x 0 + x 1 ≤ 2 ∧ 8 * x 0 + 2 * x 1 ≤ 17 := by
  -- Read the matrix inequality row by row.
  rw [relaxation, mem_primal_feasible_region_iff]
  change (∀ i : Fin 4, (constraintMatrix *ᵥ x) i ≤ constraintRhs i) ↔ _
  constructor
  · intro hx
    have h0 : -x 0 ≤ 0 := by
      simpa [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hx 0
    have h1 : -x 1 ≤ 0 := by
      simpa [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hx 1
    have h2 : -x 0 + x 1 ≤ 2 := by
      simpa [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hx 2
    have h3 : 8 * x 0 + 2 * x 1 ≤ 17 := by
      simpa [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hx 3
    refine ⟨?_, ?_, ?_, h3⟩
    · linarith
    · linarith
    · linarith
  · rintro ⟨hx0, hx1, hrow₁, hrow₂⟩ i
    fin_cases i
    · simp [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      linarith
    · simp [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      linarith
    · simp [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      linarith
    · simpa [constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hrow₂

/-- The embedded integer-feasible points of the original pure integer program. -/
def integerFeasibleSet : Set (Fin 2 → ℝ) :=
  mixed_integer_feasible_set
    constraintMatrix
    constraintRhs
    integerIndices

/-- Membership in `integerFeasibleSet` means feasibility in the original
relaxation together with integrality of both coordinates. -/
theorem mem_integerFeasibleSet_iff
    {x : Fin 2 → ℝ} :
    x ∈ integerFeasibleSet ↔
      x ∈ relaxation ∧
        x 0 ∈ Set.range (fun z : ℤ ↦ (z : ℝ)) ∧
          x 1 ∈ Set.range (fun z : ℤ ↦ (z : ℝ)) := by
  -- Expand the mixed-integer set and read the two integrality conditions coordinatewise.
  rw [integerFeasibleSet, mem_mixed_integer_feasible_set_iff constraintMatrix constraintRhs
    integerIndices x]
  constructor
  · intro hx
    rcases hx with ⟨hxrel, hint⟩
    refine ⟨(mem_primal_feasible_region_iff constraintMatrix constraintRhs x).2 hxrel, ?_, ?_⟩
    · rcases hint 0 (by simp [integerIndices]) with ⟨z, hz⟩
      exact ⟨z, hz.symm⟩
    · rcases hint 1 (by simp [integerIndices]) with ⟨z, hz⟩
      exact ⟨z, hz.symm⟩
  · rintro ⟨hxrel, hx0, hx1⟩
    refine ⟨(mem_primal_feasible_region_iff constraintMatrix constraintRhs x).1 hxrel, ?_⟩
    intro j hj
    fin_cases j
    · rcases hx0 with ⟨z, hz⟩
      exact ⟨z, hz.symm⟩
    · rcases hx1 with ⟨z, hz⟩
      exact ⟨z, hz.symm⟩

/-- The coefficient vector `(5, 2)` of the first Gomory mixed integer cut. -/
def firstCutCoefficients : Fin 2 → ℝ :=
  ![(5 : ℝ), 2]

/-- The Gomory mixed integer cut `5 x₁ + 2 x₂ ≤ 11` obtained after the first tableau. -/
def firstCut : Set (Fin 2 → ℝ) :=
  {x | firstCutCoefficients ⬝ᵥ x ≤ 11}

/-- Membership in `firstCut` is the inequality `5 x₁ + 2 x₂ ≤ 11`. -/
theorem mem_firstCut_iff
    {x : Fin 2 → ℝ} :
    x ∈ firstCut ↔ 5 * x 0 + 2 * x 1 ≤ 11 := by
  -- Expand the `Fin 2` dot product in the displayed cut.
  simp [firstCut, firstCutCoefficients, dotProduct,
    Fin.sum_univ_two]

/-- The coefficient vector `(0, 1)` of the Gomory fractional cut. -/
def fractionalCutCoefficients : Fin 2 → ℝ :=
  ![(0 : ℝ), 1]

/-- The Gomory fractional cut `x₂ ≤ 3` generated from the same tableau row. -/
def fractionalCut : Set (Fin 2 → ℝ) :=
  {x | fractionalCutCoefficients ⬝ᵥ x ≤ 3}

/-- Membership in `fractionalCut` is the inequality `x₂ ≤ 3`. -/
theorem mem_fractionalCut_iff
    {x : Fin 2 → ℝ} :
    x ∈ fractionalCut ↔ x 1 ≤ 3 := by
  -- Expand the `Fin 2` dot product in the fractional cut.
  simp [fractionalCut, fractionalCutCoefficients, dotProduct,
    Fin.sum_univ_two]

/-- The relaxation obtained by adding the first Gomory mixed integer cut. -/
def firstStrengthenedRelaxation : Set (Fin 2 → ℝ) :=
  relaxation ∩ firstCut

/-- Membership in `firstStrengthenedRelaxation` means satisfying the original
relaxation and the first Gomory mixed integer cut. -/
theorem mem_firstStrengthenedRelaxation_iff
    {x : Fin 2 → ℝ} :
    x ∈ firstStrengthenedRelaxation ↔
      x ∈ relaxation ∧ x ∈ firstCut := by
  -- The first strengthened relaxation is defined as an intersection.
  rfl

/-- The coefficient vector `(3, 1)` of the second Gomory mixed integer cut. -/
def secondCutCoefficients : Fin 2 → ℝ :=
  ![(3 : ℝ), 1]

/-- The Gomory mixed integer cut `3 x₁ + x₂ ≤ 6` obtained after resolving once. -/
def secondCut : Set (Fin 2 → ℝ) :=
  {x | secondCutCoefficients ⬝ᵥ x ≤ 6}

/-- Membership in `secondCut` is the inequality `3 x₁ + x₂ ≤ 6`. -/
theorem mem_secondCut_iff
    {x : Fin 2 → ℝ} :
    x ∈ secondCut ↔ 3 * x 0 + x 1 ≤ 6 := by
  -- Expand the `Fin 2` dot product in the second cut.
  simp [secondCut, secondCutCoefficients, dotProduct,
    Fin.sum_univ_two]

/-- The relaxation obtained after adding both Gomory mixed integer cuts. -/
def secondStrengthenedRelaxation : Set (Fin 2 → ℝ) :=
  firstStrengthenedRelaxation ∩ secondCut

/-- Membership in `secondStrengthenedRelaxation` means satisfying the first
strengthened relaxation together with the second Gomory mixed integer cut. -/
theorem mem_secondStrengthenedRelaxation_iff
    {x : Fin 2 → ℝ} :
    x ∈ secondStrengthenedRelaxation ↔
      x ∈ firstStrengthenedRelaxation ∧ x ∈ secondCut := by
  -- The second strengthened relaxation is also defined as an intersection.
  rfl

/-- The fractional optimum `(1.3, 3.3)` of the original LP relaxation. -/
noncomputable def fractionalSolution : Fin 2 → ℝ :=
  ![(13 : ℝ) / 10, (33 : ℝ) / 10]

/-- The final integer solution `(1, 3)` obtained after adding the two Gomory mixed integer cuts. -/
def finalSolution : Fin 2 → ℝ :=
  ![(1 : ℝ), (3 : ℝ)]

/-- The objective is a positive linear combination of the two cut
left-hand sides used in the final optimality argument. -/
lemma objective_eq_cutCombination
    (x : Fin 2 → ℝ) :
    objective x =
      (4 / 5 : ℝ) * (5 * x 0 + 2 * x 1) + (1 / 2 : ℝ) * (3 * x 0 + x 1) := by
  -- Expand the objective dot product and collect coefficients to match the two cuts.
  simp [objective, objectiveCoefficients, dotProduct,
    Fin.sum_univ_two]
  ring

/-- Every integer-feasible point has first coordinate equal to an
integer between `0` and `2`. -/
lemma integerFeasible_x0_bounds
    {x : Fin 2 → ℝ}
    (hx : x ∈ integerFeasibleSet) :
    ∃ z : ℤ, x 0 = (z : ℝ) ∧ 0 ≤ z ∧ z ≤ 2 := by
  -- Read off integrality of `x₁` and use the relaxation constraints to bound it.
  rw [mem_integerFeasibleSet_iff] at hx
  rcases hx with ⟨hxrel, hx0, -⟩
  rcases hx0 with ⟨z, hz⟩
  rw [mem_relaxation_iff] at hxrel
  rcases hxrel with ⟨hx0_nonneg, hx1_nonneg, -, hrow₂⟩
  have hx0_eq : x 0 = (z : ℝ) := by
    simpa using hz.symm
  have hz_nonneg_real : 0 ≤ (z : ℝ) := by
    simpa [hx0_eq] using hx0_nonneg
  have hz_nonneg_int : 0 ≤ z := by
    exact_mod_cast hz_nonneg_real
  have hz_mul_bound_real : 8 * (z : ℝ) ≤ 17 := by
    linarith [hrow₂, hx1_nonneg, hx0_eq]
  have hz_mul_bound : (8 : ℤ) * z ≤ 17 := by
    exact_mod_cast hz_mul_bound_real
  have hz_le_two : z ≤ 2 := by
    omega
  exact ⟨z, hz.symm, hz_nonneg_int, hz_le_two⟩

/-- Every integer-feasible point satisfies the first Gomory mixed
integer cut `5 x₁ + 2 x₂ ≤ 11`. -/
lemma integerFeasible_mem_firstCut
    {x : Fin 2 → ℝ}
    (hx : x ∈ integerFeasibleSet) :
    x ∈ firstCut := by
  -- Split on the only possible integral values of `x₁` and bound `x₂` from the relaxation.
  rcases integerFeasible_x0_bounds hx with ⟨z, hz, hz_nonneg, hz_le_two⟩
  rw [mem_integerFeasibleSet_iff] at hx
  rcases hx with ⟨hxrel, -, -⟩
  rw [mem_relaxation_iff] at hxrel
  rcases hxrel with ⟨-, -, hrow₁, hrow₂⟩
  rw [mem_firstCut_iff]
  interval_cases z
  · have hx1_le_two : x 1 ≤ 2 := by
      have hx0_zero : x 0 = 0 := by
        simpa using hz
      linarith [hrow₁, hx0_zero]
    have hx0_zero : x 0 = 0 := by
      simpa using hz
    linarith [hx0_zero, hx1_le_two]
  · have hx1_le_three : x 1 ≤ 3 := by
      have hx0_one : x 0 = 1 := by
        simpa using hz
      linarith [hrow₁, hx0_one]
    have hx0_one : x 0 = 1 := by
      simpa using hz
    linarith [hx0_one, hx1_le_three]
  · have hx1_from_second_row : 2 * x 1 ≤ 1 := by
      have hx0_two : x 0 = 2 := by
        simpa using hz
      linarith [hrow₂, hx0_two]
    have hx0_two : x 0 = 2 := by
      simpa using hz
    linarith [hx0_two, hx1_from_second_row]

/-- Every integer-feasible point satisfies the second Gomory mixed
integer cut `3 x₁ + x₂ ≤ 6`. -/
lemma integerFeasible_mem_secondCut
    {x : Fin 2 → ℝ}
    (hx : x ∈ integerFeasibleSet) :
    x ∈ secondCut := by
  -- Split on the integral value of `x₁`; only the case `x₁ = 2` needs the integrality of `x₂`.
  rcases integerFeasible_x0_bounds hx with ⟨z, hz, hz_nonneg, hz_le_two⟩
  rw [mem_integerFeasibleSet_iff] at hx
  rcases hx with ⟨hxrel, -, hx1⟩
  rw [mem_relaxation_iff] at hxrel
  rcases hxrel with ⟨-, hx1_nonneg, hrow₁, hrow₂⟩
  rw [mem_secondCut_iff]
  interval_cases z
  · have hx1_le_two : x 1 ≤ 2 := by
      have hx0_zero : x 0 = 0 := by
        simpa using hz
      linarith [hrow₁, hx0_zero]
    have hx0_zero : x 0 = 0 := by
      simpa using hz
    linarith [hx0_zero, hx1_le_two]
  · have hx1_le_three : x 1 ≤ 3 := by
      have hx0_one : x 0 = 1 := by
        simpa using hz
      linarith [hrow₁, hx0_one]
    have hx0_one : x 0 = 1 := by
      simpa using hz
    linarith [hx0_one, hx1_le_three]
  · rcases hx1 with ⟨w, hw⟩
    have hx0_two : x 0 = 2 := by
      simpa using hz
    have hx1_eq : x 1 = (w : ℝ) := by
      simpa using hw.symm
    have hw_nonneg_real : 0 ≤ (w : ℝ) := by
      simpa [hx1_eq] using hx1_nonneg
    have hw_nonneg : 0 ≤ w := by
      exact_mod_cast hw_nonneg_real
    have hw_from_second_row_real : 2 * (w : ℝ) ≤ 1 := by
      linarith [hrow₂, hx0_two, hx1_eq]
    have hw_from_second_row : (2 : ℤ) * w ≤ 1 := by
      exact_mod_cast hw_from_second_row_real
    have hw_zero : w = 0 := by
      omega
    have hx1_zero : x 1 = 0 := by
      simp [hx1_eq, hw_zero]
    linarith [hx0_two, hx1_zero]

/-- Eliminating the slack variables
`x₃ = 2 + x₁ - x₂` and `x₄ = 17 - 8 x₁ - 2 x₂` from the tableau cut `6 x₃ + 7 x₄ ≥ 21`
yields the inequality `5 x₁ + 2 x₂ ≤ 11` in the original-variable space. -/
theorem firstCut_slack_elimination
    (x : Fin 2 → ℝ) :
    21 ≤ 6 * (2 + x 0 - x 1) + 7 * (17 - 8 * x 0 - 2 * x 1) ↔
      5 * x 0 + 2 * x 1 ≤ 11 := by
  -- Clear the slack-substitution arithmetic to expose the original-variable inequality.
  constructor <;> intro h <;> linarith

/-- The formulation strengthened by the first Gomory mixed integer cut is
contained in the formulation obtained from the Gomory fractional cut `x₂ ≤ 3`. -/
theorem firstStrengthenedRelaxation_subset_fractionalCut :
    firstStrengthenedRelaxation ⊆ fractionalCut := by
  intro x hx
  -- Combine the original row `-x₁ + x₂ ≤ 2` with the first mixed cut `5 x₁ + 2 x₂ ≤ 11`.
  rw [mem_firstStrengthenedRelaxation_iff] at hx
  rcases hx with ⟨hxrel, hxcut⟩
  rw [mem_relaxation_iff] at hxrel
  rcases hxrel with ⟨-, -, hrow₁, -⟩
  rw [mem_firstCut_iff] at hxcut
  rw [mem_fractionalCut_iff]
  linarith

/-- Eliminating the slack variables
`x₄ = 17 - 8 x₁ - 2 x₂` and `x₅ = 11 - 5 x₁ - 2 x₂` from the tableau cut `x₄ + 2 x₅ ≥ 3`
yields the inequality `3 x₁ + x₂ ≤ 6` in the original-variable space. -/
theorem secondCut_slack_elimination
    (x : Fin 2 → ℝ) :
    3 ≤ (17 - 8 * x 0 - 2 * x 1) + 2 * (11 - 5 * x 0 - 2 * x 1) ↔
      3 * x 0 + x 1 ≤ 6 := by
  -- Clear the second slack-substitution arithmetic to expose the next cut in original variables.
  constructor <;> intro h <;> linarith

/-- The fractional LP optimum `(1.3, 3.3)` is cut off by the first Gomory
mixed integer cut. -/
theorem fractionalSolution_not_mem_firstStrengthenedRelaxation :
    fractionalSolution ∉ firstStrengthenedRelaxation := by
  intro hx
  -- The first mixed cut already excludes the LP optimum `(1.3, 3.3)`.
  rw [mem_firstStrengthenedRelaxation_iff] at hx
  rcases hx with ⟨-, hxcut⟩
  rw [mem_firstCut_iff] at hxcut
  norm_num [fractionalSolution] at hxcut

/-- The point `(1, 3)` is feasible for the original pure integer program. -/
theorem finalSolution_mem_integerFeasibleSet :
    finalSolution ∈ integerFeasibleSet := by
  -- Check the relaxation inequalities and exhibit integer witnesses for both coordinates.
  rw [mem_integerFeasibleSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_relaxation_iff]
    norm_num [finalSolution]
  · exact ⟨1, by simp [finalSolution]⟩
  · exact ⟨3, by simp [finalSolution]⟩

/-- The point `(1, 3)` satisfies both Gomory mixed integer cuts. -/
theorem finalSolution_mem_secondStrengthenedRelaxation :
    finalSolution ∈ secondStrengthenedRelaxation := by
  -- Reuse integer feasibility and the validity of both Gomory cuts for integer-feasible points.
  have hfinal_feasible : finalSolution ∈ integerFeasibleSet :=
    finalSolution_mem_integerFeasibleSet
  have hfinal_relaxation : finalSolution ∈ relaxation := by
    rw [mem_integerFeasibleSet_iff] at hfinal_feasible
    exact hfinal_feasible.1
  rw [mem_secondStrengthenedRelaxation_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_firstStrengthenedRelaxation_iff]
    refine ⟨?_, ?_⟩
    · exact hfinal_relaxation
    · exact
        integerFeasible_mem_firstCut
          hfinal_feasible
  · exact
      integerFeasible_mem_secondCut
        hfinal_feasible

/-- The objective value at the final solution `(1, 3)` is `59 / 5 = 11.8`. -/
theorem objective_finalSolution :
    objective finalSolution = (59 : ℝ) / 5 := by
  -- Expand the two-coordinate dot product and evaluate it at `(1, 3)`.
  norm_num [objective, objectiveCoefficients,
    finalSolution, dotProduct, Fin.sum_univ_two]

/-- The point `(1, 3)` is optimal for the original pure integer program. -/
theorem finalSolution_optimal
    {x : Fin 2 → ℝ}
    (hx : x ∈ integerFeasibleSet) :
    objective x ≤ objective finalSolution := by
  -- Bound the objective by the two Gomory cuts, then evaluate the resulting linear combination.
  have hfirst : 5 * x 0 + 2 * x 1 ≤ 11 := by
    exact (mem_firstCut_iff).1 (integerFeasible_mem_firstCut hx)
  have hsecond : 3 * x 0 + x 1 ≤ 6 := by
    exact (mem_secondCut_iff).1 (integerFeasible_mem_secondCut hx)
  calc
    objective x
        = (4 / 5 : ℝ) * (5 * x 0 + 2 * x 1) + (1 / 2 : ℝ) * (3 * x 0 + x 1) := by
          rw [objective_eq_cutCombination]
    _ ≤ (4 / 5 : ℝ) * 11 + (1 / 2 : ℝ) * 6 := by
          linarith
    _ = (59 : ℝ) / 5 := by
          norm_num
    _ = objective finalSolution := by
          symm
          exact objective_finalSolution

end ReasLib.Optimization.IntegerProgramming.GomoryTwoVariable
