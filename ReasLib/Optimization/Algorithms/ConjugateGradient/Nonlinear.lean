module

public import Mathlib.Analysis.Calculus.Gradient.Basic

public section

universe u

namespace NonlinearConjugateGradient

/-- The sequence `g` gives the gradient of `J` at each iterate of `f`. -/
abbrev HasGradientSequence {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f g : ℕ → H) : Prop :=
  ∀ v : ℕ, g v = gradient J (f v)

/-- The initial direction is the negative initial gradient, `p 0 = -g 0`. -/
abbrev HasInitialDirection {H : Type u}
    [AddCommGroup H]
    (g p : ℕ → H) : Prop :=
  p 0 = -g 0

/-- The initial scalar `δ 0` is the squared norm of the initial gradient `g 0`. -/
abbrev HasInitialDelta {H : Type u}
    [NormedAddCommGroup H]
    (g : ℕ → H) (δ : ℕ → ℝ) : Prop :=
  δ 0 = ‖g 0‖ ^ 2

/-- Each iterate is obtained by stepping along the successor direction:
`f (v + 1) = f v + τ v • p (v + 1)`. -/
abbrev HasSuccessorDirectionStep {H : Type u}
    [AddCommGroup H] [Module ℝ H]
    (f p : ℕ → H) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, f (v + 1) = f v + τ v • p (v + 1)

/-- At each successor index, `δ (v + 1)` is the squared norm of `g (v + 1)`. -/
abbrev HasDeltaUpdate {H : Type u}
    [NormedAddCommGroup H]
    (g : ℕ → H) (δ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, δ (v + 1) = ‖g (v + 1)‖ ^ 2

/-- The Fletcher–Reeves coefficients satisfy `β v = δ (v + 1) / δ v` at every index. -/
abbrev HasFletcherReevesRatio (δ β : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, β v = δ (v + 1) / δ v

/-- The successor direction satisfies `p (v + 1) = -g (v + 1) + β v • p v`. -/
abbrev HasDirectionUpdate {H : Type u}
    [AddCommGroup H] [Module ℝ H]
    (g p : ℕ → H) (β : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, p (v + 1) = -g (v + 1) + β v • p v

end NonlinearConjugateGradient
