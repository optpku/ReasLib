/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Localization.Rat
public import ReasLib.Optimization.Algorithms.CuttingPlane.Gomory
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Executions of Gomory's lexicographic cutting-plane method

An execution records rational basic solutions through their chosen bases,
including the objective coordinate, the original decision variables and the
variables introduced by previous cuts. At a solved stage with nonintegral
decision variables, the selected row is the first fractional coordinate in
the objective-and-decision prefix, and its cut is adjoined to the relaxation.

The refinement lemmas identify the selected row and express the next
relaxation as an intersection with the Gomory fractional cut in the original
decision coordinates.
-/

@[expose] public section

open IsLocalization

namespace GomoryLexicographic

variable {n : ℕ}

/-- An affine inequality in `k` variables, written `a · x ≤ β`. -/
structure AffineCut (k : ℕ) where
  coeff : Fin k → ℚ
  rhs : ℚ

namespace AffineCut

/-- The coefficients of the original decision variables `x̄₁, ..., x̄ₙ` inside a stage cut whose
coordinates are ordered as `x̄₀, x̄₁, ..., x̄ₙ` followed by the previously introduced cut
variables. -/
def decisionCoeff {n t : ℕ} (cut : AffineCut (n + t + 1)) : Fin n → ℚ :=
  fun j ↦
    cut.coeff
      ⟨j.1.succ, by
        exact Nat.lt_succ_iff.mpr
          (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_add_right n t))⟩

/-- The original decision-variable columns that contribute nontrivially to the Gomory fractional
cut obtained from the recorded stage cut. -/
def decisionColumns {n t : ℕ} (cut : AffineCut (n + t + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ Int.fract (cut.decisionCoeff j) ≠ 0

end AffineCut

/-- A stage-`t` basic solution for Gomory's lexicographic method records `x̄₀`, the original
variables `x̄₁, ..., x̄ₙ`, and the `t` additional variables introduced by previously added cuts. -/
structure StageSolution (n t : ℕ) where
  objective_value : ℚ
  decision_value : Fin n → ℚ
  cut_value : Fin t → ℚ

namespace StageSolution

/-- The coordinate `x̄_h` for `h ∈ {0, ..., n}`, with `h = 0` corresponding to `x̄₀`. -/
def prefixValue {n t : ℕ} (xbar : StageSolution n t) : Fin (n + 1) → ℚ :=
  Fin.cases xbar.objective_value xbar.decision_value

/-- The original decision variables `x̄₁, ..., x̄ₙ` are integral. -/
def hasIntegralDecisionPart {n t : ℕ} (xbar : StageSolution n t) : Prop :=
  ∀ i : Fin n, IsInteger ℤ (xbar.decision_value i)

/-- The index `h` is the smallest index in `{0, ..., n}` whose corresponding prefix coordinate of
the basic solution is fractional. -/
def isSmallestFractionalPrefixIndex
    {n t : ℕ} (xbar : StageSolution n t) (h : Fin (n + 1)) : Prop :=
  ¬ IsInteger ℤ (xbar.prefixValue h) ∧
    ∀ j : Fin (n + 1), j < h → IsInteger ℤ (xbar.prefixValue j)

/-- The smallest fractional prefix index, when it exists, is unique. -/
theorem eq_of_isSmallestFractionalPrefixIndex
    {n t : ℕ}
    {xbar : StageSolution n t}
    {h k : Fin (n + 1)}
    (hh : isSmallestFractionalPrefixIndex xbar h)
    (hk : isSmallestFractionalPrefixIndex xbar k) :
    h = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hh.1 (hk.2 h hlt)
  · exact hk.1 (hh.2 k hgt)

/-- If every prefix coordinate `x̄₀, …, x̄ₙ` is integral,
then the original decision variables are integral as well. -/
theorem hasIntegralDecisionPart_of_prefix_integral
    {n t : ℕ}
    {xbar : StageSolution n t}
    (hall : ∀ i : Fin (n + 1), IsInteger ℤ (xbar.prefixValue i)) :
    hasIntegralDecisionPart xbar := by
  -- The decision coordinates are exactly the nonzero prefix coordinates.
  intro i
  simpa [StageSolution.prefixValue] using hall i.succ

end StageSolution

open StageSolution

/-- A stage-indexed execution of Gomory's lexicographic cutting plane method records the chosen
bases, the selected fractional row index, and the cut proposed at each stage. Refinement laws
specify lexicographic optimality and cut addition at nonterminal stages. The associated basic
solution is the one attached to the recorded basis via `basic_solution_of`. -/
structure Execution
    (n : ℕ) (Basis : ℕ → Type) where
  basis : ∀ t, Basis t
  fractional_index : ℕ → Fin (n + 1)
  generated_cut : ∀ t, AffineCut (n + t + 1)

namespace Execution

/-- The basic solution attached to the recorded stage-`t` basis. -/
def stageSolution
    {n : ℕ} {Basis : ℕ → Type}
    (execution : Execution n Basis)
    (basic_solution_of : ∀ t, Basis t → StageSolution n t)
    (t : ℕ) : StageSolution n t :=
  basic_solution_of t (execution.basis t)

section

variable {Basis : ℕ → Type}
variable (execution : Execution n Basis)
variable (stage_has_solution : ℕ → Prop)
variable (is_lexicographically_optimal_basis : ∀ t, Basis t → Prop)
variable (basic_solution_of : ∀ t, Basis t → StageSolution n t)
variable (original_problem_infeasible : Prop)
variable (is_optimal_original_solution : (Fin n → ℚ) → Prop)
variable (is_cut_generated_from_tableau_row :
  ∀ {t}, Basis t → Fin (n + 1) → AffineCut (n + t + 1) → Prop)
variable (next_stage_adds_cut : ∀ t, AffineCut (n + t + 1) → Prop)

/-- At stage `t`, infeasibility is detected when unsolved; solved stages have an optimal basis,
integral decision parts are optimal, and nonintegral parts select the smallest fractional prefix
index and generate the cut adjoined at the next stage. -/
def StagewiseClause (t : ℕ) : Prop :=
  (¬ stage_has_solution t → original_problem_infeasible) ∧
    (stage_has_solution t →
      is_lexicographically_optimal_basis t (execution.basis t) ∧
        (hasIntegralDecisionPart (execution.stageSolution basic_solution_of t) →
          is_optimal_original_solution
            (execution.stageSolution basic_solution_of t).decision_value) ∧
          (¬ hasIntegralDecisionPart (execution.stageSolution basic_solution_of t) →
            isSmallestFractionalPrefixIndex
                (execution.stageSolution basic_solution_of t)
                (execution.fractional_index t) ∧
              is_cut_generated_from_tableau_row
                (execution.basis t) (execution.fractional_index t)
                (execution.generated_cut t) ∧
                next_stage_adds_cut t (execution.generated_cut t)))

/-- A stage-indexed execution refines a lexicographic cutting-plane method when the method
iterate is the real-valued prefix of each stage solution, the canonical method cut data is the original-variable part of the recorded generated cut, and the
remaining recorded data satisfy the conditional stagewise clause. -/
@[mk_iff refines_iff]
structure Refines (method : GomoryLexicographicCuttingPlaneMethod n) : Prop where
  /-- The iterate is the real-valued prefix of the stage solution attached to the
  recorded stage basis. -/
  iterates_eq :
    ∀ t,
      method.iterates t =
        fun h ↦ ((execution.stageSolution basic_solution_of t).prefixValue h : ℝ)
  /-- The cut columns are the original-variable columns with nonzero fractional
  coefficient in the recorded stage cut. -/
  cutColumns_eq :
    ∀ t, method.cutColumns t = (execution.generated_cut t).decisionColumns
  /-- The cut coefficients are the original-variable coefficients of the recorded stage
  cut. -/
  cutCoeff_eq :
    ∀ t, method.cutCoeff t = (execution.generated_cut t).decisionCoeff
  /-- The cut right-hand side is the right-hand side of the recorded stage cut. -/
  cutRhs_eq :
    ∀ t, method.cutRhs t = (execution.generated_cut t).rhs
  /-- Whenever the execution records that the next stage is obtained by adjoining its generated
  cut, the relaxation step is exactly the cut induced by the original-variable part of
  that recorded cut. -/
  next_stage_eq :
    ∀ t,
      next_stage_adds_cut t (execution.generated_cut t) →
        method.relaxation (t + 1) =
          method.relaxation t ∩
            gomory_fractional_cut
              (execution.generated_cut t).decisionColumns
              (execution.generated_cut t).decisionCoeff
              (execution.generated_cut t).rhs
  /-- The conditional stagewise clause holds at every stage. -/
  stagewise : ∀ t,
    execution.StagewiseClause stage_has_solution is_lexicographically_optimal_basis
      basic_solution_of original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut t

attribute [inherit_doc Refines] refines_iff

variable {method : GomoryLexicographicCuttingPlaneMethod n}

/-- In a refining execution, the iterate is the real-valued prefix of the recorded
stage solution. -/
theorem iterates_eq
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    (t : ℕ) :
    method.iterates t =
      fun h ↦ ((execution.stageSolution basic_solution_of t).prefixValue h : ℝ) :=
  hrefines.iterates_eq t

/-- In a refining execution, the cut columns are exactly the original-variable columns
of the recorded stage cut with nonzero fractional coefficient. -/
theorem cutColumns_eq
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    (t : ℕ) :
    method.cutColumns t = (execution.generated_cut t).decisionColumns :=
  hrefines.cutColumns_eq t

/-- In a refining execution, the cut coefficients are the original-variable
coefficients of the recorded stage cut. -/
theorem cutCoeff_eq
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    (t : ℕ) :
    method.cutCoeff t = (execution.generated_cut t).decisionCoeff :=
  hrefines.cutCoeff_eq t

/-- In a refining execution, the cut right-hand side is the recorded stage cut
right-hand side. -/
theorem cutRhs_eq
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    (t : ℕ) :
    method.cutRhs t = (execution.generated_cut t).rhs :=
  hrefines.cutRhs_eq t

/-- In a refining execution, any recorded next-stage cut addition agrees with the canonical
relaxation step determined by the original-variable part of the recorded stage cut. -/
theorem next_stage_eq
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    {t : ℕ}
    (hnext : next_stage_adds_cut t (execution.generated_cut t)) :
    method.relaxation (t + 1) =
      method.relaxation t ∩
        gomory_fractional_cut
          (execution.generated_cut t).decisionColumns
          (execution.generated_cut t).decisionCoeff
          (execution.generated_cut t).rhs :=
  hrefines.next_stage_eq t hnext

/-- In a refining execution, the conditional stagewise clause holds at every stage. -/
def stagewise
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    (t : ℕ) :
    execution.StagewiseClause stage_has_solution is_lexicographically_optimal_basis
      basic_solution_of original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut t :=
  hrefines.stagewise t

/-- In a refining execution, every solved stage with a nonintegral decision part identifies
the relaxation step using the method's own cut fields. -/
theorem relaxation_step_eq_of_nonintegral
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    {t : ℕ}
    (ht : stage_has_solution t)
    (hnonint : ¬ hasIntegralDecisionPart (execution.stageSolution basic_solution_of t)) :
    method.relaxation (t + 1) =
      method.relaxation t ∩
        gomory_fractional_cut (method.cutColumns t) (method.cutCoeff t) (method.cutRhs t) := by
  have hnext :
      next_stage_adds_cut t (execution.generated_cut t) :=
    ((hrefines.stagewise t).2 ht).2.2 hnonint |>.2.2
  rw [hrefines.cutColumns_eq t, hrefines.cutCoeff_eq t, hrefines.cutRhs_eq t]
  exact hrefines.next_stage_eq t hnext

/-- In a refining execution, every solved stage with nonintegral decision
part selects exactly the recorded smallest fractional prefix index. -/
theorem selectedRow_eq_some_fractionalIndex
    (hrefines : execution.Refines stage_has_solution is_lexicographically_optimal_basis basic_solution_of
      original_problem_infeasible is_optimal_original_solution
      is_cut_generated_from_tableau_row next_stage_adds_cut method)
    {t : ℕ}
    (ht : stage_has_solution t)
    (hnonint : ¬ hasIntegralDecisionPart (execution.stageSolution basic_solution_of t)) :
    method.selectedRow t = some (execution.fractional_index t) := by
  let xbar := execution.stageSolution basic_solution_of t
  -- Read the method iterate in the same coordinates as the recorded stage solution.
  have hiter :
      method.iterates t = fun i ↦ (xbar.prefixValue i : ℝ) := by
    simpa [xbar] using hrefines.iterates_eq t
  cases hrow : method.selectedRow t with
  | none =>
      -- If no row is selected, every owner coordinate is integral, hence every prefix coordinate
      -- of the recorded stage solution is integral as well.
      have hall : ∀ i : Fin (n + 1), IsInteger ℤ (xbar.prefixValue i) := by
        intro i
        have hi :
            method.iterates t i ∈ Set.range (Int.cast : ℤ → ℝ) :=
          (method.selectedRow_none_iff t).1 hrow i
        have hi' : ((xbar.prefixValue i : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ)) := by
          simpa [hiter] using hi
        exact (Rat.cast_real_mem_intCast_range_iff (xbar.prefixValue i)).1 hi'
      -- Prefix integrality contradicts the assumed nonintegral decision part.
      exact (hnonint (hasIntegralDecisionPart_of_prefix_integral hall)).elim
  | some k =>
      -- A selected owner row is exactly a smallest fractional prefix coordinate after transport
      -- along the iterate comparison.
      have hk : isSmallestFractionalPrefixIndex xbar k := by
        refine ⟨?_, ?_⟩
        · intro hk_int
          have hk' : ((xbar.prefixValue k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ)) :=
            (Rat.cast_real_mem_intCast_range_iff (xbar.prefixValue k)).2 hk_int
          have hk'' : method.iterates t k ∈ Set.range (Int.cast : ℤ → ℝ) := by
            simpa [hiter] using hk'
          exact (method.selectedRow_spec hrow).2 hk''
        · intro j hj
          have hj' :
              method.iterates t j ∈ Set.range (Int.cast : ℤ → ℝ) :=
            (method.selectedRow_spec hrow).1 j hj
          have hj'' : ((xbar.prefixValue j : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ)) := by
            simpa [hiter] using hj'
          exact (Rat.cast_real_mem_intCast_range_iff (xbar.prefixValue j)).1 hj''
      have hsmallest :
          isSmallestFractionalPrefixIndex xbar (execution.fractional_index t) :=
        ((hrefines.stagewise t).2 ht).2.2 hnonint |>.1
      have hk_eq : k = execution.fractional_index t :=
        eq_of_isSmallestFractionalPrefixIndex hk hsmallest
      subst k
      rfl

end

end Execution

end GomoryLexicographic
