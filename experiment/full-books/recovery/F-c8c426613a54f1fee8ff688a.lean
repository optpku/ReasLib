import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_24
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c8c426613a54f1fee8ff688a



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

section

variable {m n : ℕ}

/- Definition 8.24 is `source-facing`: the new data in the textbook item is the feasible region
cut out by the linear inequalities `A x ≤ b` together with the simplex constraint `x ∈ Δ_n`.
The owner abstraction for optimality itself is mathlib's `IsMinOn`, so the file introduces only
the source-facing feasible set and a thin bridge theorem for the minimization statement. -/

/-  Definition 8.24: the feasible set of the linear program `(LP)` consists of the vectors
`x ∈ Δ_n = stdSimplex ℝ (Fin n)` satisfying the coordinatewise linear inequality `A x ≤ b`. -/

def recovered_0
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n)}

-- Proof sketch: unfold `simplex_linear_program_feasible_set`; membership is exactly the
-- conjunction of the coordinatewise inequality `A *ᵥ x ≤ b` and the simplex constraint
-- `x ∈ stdSimplex ℝ (Fin n)`.
/-  Membership in `simplex_linear_program_feasible_set A b` means satisfying `A x ≤ b` and
belonging to the standard simplex `Δ_n`. -/

example : @recovered_0 = @_root_.simplex_linear_program_feasible_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ↔
      A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n) := by
  first
  | exact _root_.mem_simplex_linear_program_feasible_set
  | solve | apply _root_.mem_simplex_linear_program_feasible_set <;> assumption

#print axioms recovered_1

theorem recovered_2
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y) (simplex_linear_program_feasible_set A b) x ↔
      A *ᵥ x ≤ b ∧
        x ∈ stdSimplex ℝ (Fin n) ∧
        ∀ y, A *ᵥ y ≤ b → y ∈ stdSimplex ℝ (Fin n) → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  first
  | exact _root_.isMinOn_simplex_linear_program_feasible_set_iff
  | solve | apply _root_.isMinOn_simplex_linear_program_feasible_set_iff <;> assumption

#print axioms recovered_2
end



end Recovery_F_c8c426613a54f1fee8ff688a
