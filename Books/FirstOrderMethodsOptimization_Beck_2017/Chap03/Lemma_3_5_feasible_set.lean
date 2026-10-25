module

public import ReasLib.Optimization.Constraints.FeasibleSet

universe u

section

variable {E : Type u} {m : ℕ}

/- Lemma 3.5: the feasible set cut out by the finite family of inequality constraints `g`. -/
#check (inequality_feasible_set : (Fin m → E → ℝ) → Set E)

variable {g : Fin m → E → ℝ} {x : E}

/- Lemma 3.5: membership in the feasible set means satisfying every constraint `g i x ≤ 0`. -/
#check (mem_inequality_feasible_set :
    x ∈ inequality_feasible_set g ↔ ∀ i, g i x ≤ 0)

end
