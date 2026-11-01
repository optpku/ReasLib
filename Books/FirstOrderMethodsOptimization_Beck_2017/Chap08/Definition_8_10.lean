module

public import ReasLib.Optimization.Algorithms.Stepsize.Polyak

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 8.10. Polyak's stepsize rule assigns to a point with objective value f x, optimal
value fOpt, and chosen subgradient vector g the quotient ((f x).toReal - fOpt) / (norm g) ^ 2
when g has nonzero norm, and the fallback value 1 when the norm of g is zero. -/
#check (polyak_stepsize : (E → EReal) → ℝ → E → E → ℝ)

/- Definition 8.10. If the chosen subgradient vector is zero, Polyak's stepsize rule returns the
fallback value 1. -/
#check (polyak_stepsize_zero :
    ∀ (f : E → EReal) (fOpt : ℝ) (x : E), polyak_stepsize f fOpt x (0 : E) = 1)

/- Definition 8.10. For a nonzero chosen subgradient vector, Polyak's stepsize rule is the
quotient ((f x).toReal - fOpt) / (norm g) ^ 2. -/
#check (polyak_stepsize_of_ne_zero :
    ∀ (f : E → EReal) (fOpt : ℝ) (x g : E), g ≠ 0 →
      polyak_stepsize f fOpt x g = ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ))

end

