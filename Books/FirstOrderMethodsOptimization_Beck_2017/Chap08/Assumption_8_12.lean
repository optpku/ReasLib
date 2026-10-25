import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.Subdifferential.Bounded

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Assumption 8.12: a subgradient norm bound on `f` over `C` consists of a chosen positive
real constant bounding the norm of every continuous-dual subgradient at every point of `C`. -/
#check (_root_.SubgradientNormBoundOn : (E → EReal) → Set E → Type)

#check (_root_.SubgradientNormBoundOn.L_f :
  {f : E → EReal} → {C : Set E} → SubgradientNormBoundOn f C → ℝ)

#check (_root_.SubgradientNormBoundOn.L_f_pos :
  ∀ {f : E → EReal} {C : Set E} (h : SubgradientNormBoundOn f C), 0 < h.L_f)

#check (_root_.SubgradientNormBoundOn.norm_le :
  ∀ {f : E → EReal} {C : Set E} (h : SubgradientNormBoundOn f C)
    {x : E} {g : StrongDual ℝ E}
    (hx : x ∈ C) (hg : g ∈ strongDualSubdifferential f x), ‖g‖ ≤ h.L_f)

#check (_root_.SubgradientNormBoundOn.bound :
  {f : E → EReal} → {C : Set E} → SubgradientNormBoundOn f C → ℝ)

end
