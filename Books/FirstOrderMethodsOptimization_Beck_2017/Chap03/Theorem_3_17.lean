module

public import ReasLib.Analysis.Convex.SubdifferentialSum

open scoped BigOperators Pointwise

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 3.17: for a finite family of real-valued convex functions, the subdifferential of
their pointwise sum is the sum of their subdifferentials. -/
#check (_root_.subdifferentialAt_finset_sum_eq_sum_subdifferentialAt :
  ∀ {m : ℕ} (f : Fin m → E → ℝ) (x : E),
    (∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) →
      subdifferentialAt (fun y ↦ ∑ i : Fin m, f i y) x =
        ∑ i : Fin m, subdifferentialAt (f i) x)

end
