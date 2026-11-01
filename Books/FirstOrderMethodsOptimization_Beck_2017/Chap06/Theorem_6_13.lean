module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Quadratic

noncomputable section

universe u

open scoped Pointwise RealInnerProductSpace

@[expose] public section Theorem6_13

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 6.13: quadratic-linear perturbation of the proximal mapping. -/
#check (proximal_mapping_quadratic_perturbation :
    ∀ (g : E → EReal) (c : ℝ) (hc : -1 < c) (a x : E),
      prox[g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)] x =
        prox[((c + 1)⁻¹ : EReal) • g] (((c + 1)⁻¹) • (x - a)))

end Theorem6_13
