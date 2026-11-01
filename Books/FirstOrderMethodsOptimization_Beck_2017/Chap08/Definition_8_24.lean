module

public import ReasLib.Analysis.Optimization.FeasibleSet
public import ReasLib.Optimization.Constraints.FeasibleSet

open Matrix

section

variable {m n : ℕ}

/- Definition 8.24: the feasible region consists of vectors in the standard simplex satisfying
 the coordinatewise linear inequality `A x ≤ b`. -/
#check (_root_.simplex_linear_program_feasible_set :
  Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Set (Fin n → ℝ))

/- Definition 8.24: membership means satisfying `A x ≤ b` and belonging to the standard
simplex `Δ_n`. -/
#check (_root_.mem_simplex_linear_program_feasible_set :
  ∀ {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ},
    x ∈ simplex_linear_program_feasible_set A b ↔
      A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n))

/- Definition 8.24: a feasible minimizer has no larger linear cost than any vector satisfying
both the matrix inequality and the simplex constraint. -/
#check (_root_.isMinOn_simplex_linear_program_feasible_set_iff :
  ∀ {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ},
    x ∈ simplex_linear_program_feasible_set A b ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y) (simplex_linear_program_feasible_set A b) x ↔
      A *ᵥ x ≤ b ∧
        x ∈ stdSimplex ℝ (Fin n) ∧
        ∀ y, A *ᵥ y ≤ b → y ∈ stdSimplex ℝ (Fin n) → c ⬝ᵥ x ≤ c ⬝ᵥ y)

end
