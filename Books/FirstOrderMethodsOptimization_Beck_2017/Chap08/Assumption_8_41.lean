module

public import ReasLib.Analysis.Optimization.ConvexProgram

open scoped BigOperators

universe u

section

variable {E : Type u} {m : ℕ}

#check (dual_projected_subgradient_feasible_set :
  (X : Set E) → (g : Fin m → E → ℝ) → Set E)

variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {x : E} {fOpt : ℝ}

#check (mem_dual_projected_subgradient_feasible_set :
  x ∈ dual_projected_subgradient_feasible_set X g ↔ x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0)

#check (dual_projected_subgradient_lagrangian :
  (f : E → ℝ) → (g : Fin m → E → ℝ) → (lam : Fin m → NNReal) → E → ℝ)

#check (dual_projected_subgradient_lagrangian_apply :
  ∀ (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) (x : E),
    dual_projected_subgradient_lagrangian f g lam x =
      f x + ∑ i, (lam i : ℝ) * g i x)

variable [AddCommMonoid E] [Module ℝ E]

/- Assumption 8.41 fixes the standing hypotheses for the convex inequality-constrained primal
problem used by the dual projected subgradient method. Its ambient set, objective, constraint
family, specified optimal set and optimal value are recorded by the following class. -/
#check (IsDualProjectedSubgradientProblem :
  (X XStar : Set E) → (f : E → ℝ) → (g : Fin m → E → ℝ) → (fOpt : ℝ) → Prop)

variable [h : IsDualProjectedSubgradientProblem X XStar f g fOpt]

#check (instFactDualProjectedSubgradientOptimalSetNonemptyAndOptimalValueIsGLB :
  Fact (XStar.Nonempty ∧ IsGLB (f '' dual_projected_subgradient_feasible_set X g) fOpt))

end
