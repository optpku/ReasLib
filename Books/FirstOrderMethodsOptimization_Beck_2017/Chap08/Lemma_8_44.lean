module

public import ReasLib.Analysis.Optimization.Lagrangian
public import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_41

universe u

section

variable {E : Type u} {m : ℕ}

/- Lemma 8.44 (feasibility): a point of the ambient set with vanishing constraints is feasible. -/
#check (constraint_eq_zero_mem_dual_projected_subgradient_feasible_set :
  ∀ {X : Set E} {g : Fin m → E → ℝ} {xBar : E},
    xBar ∈ X → (∀ i : Fin m, g i xBar = 0) →
      xBar ∈ dual_projected_subgradient_feasible_set X g)

/- Lemma 8.44 (Lagrangian evaluation): vanishing constraints identify the Lagrangian value
with the objective value. -/
#check (dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero :
  ∀ {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E},
    (∀ i : Fin m, g i xBar = 0) →
      dual_projected_subgradient_lagrangian f g lamBar xBar = f xBar)

/- Lemma 8.44 (feasible-point comparison): nonnegative multipliers make the Lagrangian value
at most the objective value at every feasible point. -/
#check (dual_projected_subgradient_lagrangian_le_objective_of_feasible :
  ∀ {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {x : E},
    x ∈ dual_projected_subgradient_feasible_set X g →
      dual_projected_subgradient_lagrangian f g lamBar x ≤ f x)

/- Lemma 8.44: if a point in the ambient set minimizes the Lagrangian there for a nonnegative
multiplier vector and has vanishing constraints, it is feasible and minimizes the objective
on the full inequality-constrained feasible set. -/
#check (primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero :
  ∀ {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E},
    xBar ∈ X →
      IsMinOn (dual_projected_subgradient_lagrangian f g lamBar) X xBar →
      (∀ i : Fin m, g i xBar = 0) →
      xBar ∈ dual_projected_subgradient_feasible_set X g ∧
        IsMinOn f (dual_projected_subgradient_feasible_set X g) xBar)

end
