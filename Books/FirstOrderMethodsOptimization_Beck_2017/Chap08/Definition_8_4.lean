module

public import ReasLib.Analysis.Optimization.LineSearch
public import ReasLib.Optimization.Algorithms.Stepsize.LineSearch

@[expose] public section

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Definition 8.4: exact line search chooses a nonnegative stepsize minimizing the objective
along the negative gradient ray from the current iterate. -/
#check (exact_line_search_stepsizes : (E → ℝ) → E → Set ℝ)

#check (mem_exact_line_search_stepsizes_iff :
  ∀ {f : E → ℝ} {x : E} {t : ℝ},
    t ∈ exact_line_search_stepsizes f x ↔
      0 ≤ t ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t)

#check (exact_line_search_stepsizes_subset_Ici :
  ∀ (f : E → ℝ) (x : E), exact_line_search_stepsizes f x ⊆ Set.Ici (0 : ℝ))

end
