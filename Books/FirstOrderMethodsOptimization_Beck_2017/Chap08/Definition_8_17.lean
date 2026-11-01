module

public import ReasLib.Analysis.Optimization.FeasibleSet
public import ReasLib.Optimization.Constraints.FeasibleSet

universe u v

@[expose] public section

section

variable {E : Type u} {m : ℕ}

/- Definition 8.17: the inequality-constrained primal feasible set is the intersection of
an ambient set with all the inequality constraints. The canonical family is index-first;
the source's point-first family `g` corresponds to `fun i x => g x i`. -/
#check (dual_projected_subgradient_feasible_set (E := E) (m := m) :
  Set E → (Fin m → E → ℝ) → Set E)

variable {X : Set E} {g : E → Fin m → ℝ} {x : E}

/- Definition 8.17: membership means belonging to the ambient set and satisfying every
inequality in the original point-first family. -/
#check (mem_dual_projected_subgradient_feasible_set (X := X) (g := fun i x => g x i)
    (x := x) :
  x ∈ dual_projected_subgradient_feasible_set X (fun i x => g x i) ↔
    x ∈ X ∧ ∀ i : Fin m, g x i ≤ 0)

variable {α : Type v} [Preorder α] {f : E → α}

/- Definition 8.17: a feasible point minimizes the objective exactly when its value is at
most the value at every other point satisfying the ambient-set and inequality constraints. -/
#check (isMinOn_dual_projected_subgradient_feasible_set_iff (f := f) (X := X)
    (g := fun i x => g x i) (x := x) :
  x ∈ dual_projected_subgradient_feasible_set X (fun i x => g x i) ∧
    IsMinOn f (dual_projected_subgradient_feasible_set X (fun i x => g x i)) x ↔
    x ∈ X ∧
      (∀ i : Fin m, g x i ≤ 0) ∧
      ∀ y, y ∈ X → (∀ i : Fin m, g y i ≤ 0) → f x ≤ f y)

end
