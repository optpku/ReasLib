module

public import ReasLib.Optimization.Problems.ConstrainedProblem

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 10.59: the constrained problem `min {h(x) | x ∈ C}` has a nonempty, closed,
convex feasible set `C`, and its objective `h : E → ℝ` is globally convex and
`ℓh`-Lipschitz. -/
#check (IsConvexLipschitzConstrainedMinimizationProblem : (E → ℝ) → Set E → NNReal → Prop)

/- A constrained convex Lipschitz minimization problem canonically makes the real-valued
objective proper after coercion to `EReal`. -/
#check (IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper :
    ∀ {h : E → ℝ} {C : Set E} {ℓh : NNReal}
      (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh),
      IsProperExtendedRealFunction h.toEReal)

/- A constrained convex Lipschitz minimization problem makes the real-valued objective
lower semicontinuous after coercion to `EReal`. -/
#check (IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous :
    ∀ {h : E → ℝ} {C : Set E} {ℓh : NNReal}
      (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh),
      LowerSemicontinuous h.toEReal)

/- A constrained convex Lipschitz minimization problem makes the real-valued objective convex
after coercion to `EReal`. -/
#check (IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex :
    ∀ {h : E → ℝ} {C : Set E} {ℓh : NNReal}
      (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh),
      is_convex_function h.toEReal)

end
