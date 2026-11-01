module

public import Mathlib.Analysis.Convex.Basic
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
public import ReasLib.Analysis.Convex.Subdifferential

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

#check (_root_.subdifferential : (E → EReal) → E → Set (Module.Dual ℝ E))

/- Definition 3.2: membership in the subdifferential means being a subgradient at the given
point. -/
#check (_root_.mem_subdifferential :
  ∀ {f : E → EReal} {x : E} {g : Module.Dual ℝ E},
    g ∈ ∂ f(x) ↔ is_subgradient_at f x g)

#check (_root_.subdifferential_eq_empty_of_not_mem_effective_domain :
  ∀ {f : E → EReal} {x : E}, x ∉ effective_domain f → ∂ f(x) = ∅)


/-- Evaluation of a convex combination of dual vectors is bounded by the larger
endpoint evaluation. -/
lemma Module.Dual.apply_convexCombination_le_max
    {g₁ g₂ : Module.Dual ℝ E} {z : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • g₁ + b • g₂) z) ≤ max (g₁ z) (g₂ z) := by
  simpa [smul_eq_mul] using (Convex.combo_le_max (g₁ z) (g₂ z) ha hb hab)

#check (_root_.convex_subdifferential :
  ∀ (f : E → EReal) (x : E), Convex ℝ (∂ f(x)))

end
