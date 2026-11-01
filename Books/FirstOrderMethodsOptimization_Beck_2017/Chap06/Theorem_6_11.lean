module

public import ReasLib.Analysis.Optimization.Proximal
public import ReasLib.Optimization.Proximal.Basic

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Theorem 6.11: scaling and translation of the proximal mapping. -/
#check (proximal_mapping_scaling_translation :
  ∀ (g : E → EReal) (lam : ℝ), lam ≠ 0 → ∀ (a x : E),
    prox[fun y ↦ g (lam • y + a)] x =
      (fun z ↦ lam⁻¹ • (z - a)) ''
        prox[((lam ^ 2 : ℝ) : EReal) • g] (lam • x + a))
