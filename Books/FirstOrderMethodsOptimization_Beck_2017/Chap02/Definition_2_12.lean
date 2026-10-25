module

public import ReasLib.Analysis.Convex.PolarCone

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 2.12 -/
#check (mem_polar_cone : ∀ (K : Set E) (y : Module.Dual ℝ E),
    y ∈ polar_cone K ↔ ∀ x ∈ K, y x ≤ 0)

/- Definition 2.12 -/
#check (polar_cone : Set E → PointedCone ℝ (Module.Dual ℝ E))

/- Definition 2.12 -/
#check (polar_cone_eq_neg_dual : ∀ (K : Set E),
    polar_cone K = -PointedCone.dual (Module.Dual.eval ℝ E) K)

end
