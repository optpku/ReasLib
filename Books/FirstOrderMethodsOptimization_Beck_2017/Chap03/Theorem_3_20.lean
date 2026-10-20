module

public import ReasLib.Analysis.Calculus.ChainRule

@[expose] public section

/- Theorem 3.20: Right-derivative formula for a composition at a left endpoint. -/
#check (ReasLib.derivWithin_comp_right_endpoint :
  ∀ {f g : ℝ → ℝ} {a f' g' : ℝ},
    HasDerivWithinAt f f' (Set.Ici a) a → HasDerivAt g g' (f a) →
      derivWithin (g ∘ f) (Set.Ici a) a = g' * f')
