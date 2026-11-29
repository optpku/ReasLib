module

public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `GradientMonotoneOn J C` is the Hilbert-space monotonicity condition
`0 ≤ inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂)` for all `f₁, f₂ ∈ C`. -/
def GradientMonotoneOn (J : H → ℝ) (C : Set H) : Prop :=
  ∀ ⦃f₁ f₂ : H⦄, f₁ ∈ C → f₂ ∈ C →
    0 ≤ inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂)

/-- The gradient of `J` is monotone on `C` if and only if the inner product
of each ambient gradient difference with the corresponding point displacement is nonnegative. -/
theorem gradientMonotoneOn_iff (J : H → ℝ) (C : Set H) :
    GradientMonotoneOn J C ↔
      ∀ ⦃f₁ f₂ : H⦄, f₁ ∈ C → f₂ ∈ C →
        0 ≤ inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂) := by
  rfl

/-- `GradientStrictMonotoneOn J C` is the strict Hilbert-space monotonicity condition
`0 < inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂)` for distinct
`f₁, f₂ ∈ C`. -/
def GradientStrictMonotoneOn (J : H → ℝ) (C : Set H) : Prop :=
  ∀ ⦃f₁ f₂ : H⦄, f₁ ∈ C → f₂ ∈ C → f₁ ≠ f₂ →
    0 < inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂)

/-- The gradient of `J` is strictly monotone on `C` if and only if the inner product
of each ambient gradient difference with the corresponding point displacement is positive
for all distinct points of `C`. -/
theorem gradientStrictMonotoneOn_iff (J : H → ℝ) (C : Set H) :
    GradientStrictMonotoneOn J C ↔
      ∀ ⦃f₁ f₂ : H⦄, f₁ ∈ C → f₂ ∈ C → f₁ ≠ f₂ →
        0 < inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂) := by
  rfl

/-- The within-set gradient of `f` is monotone on `Q` when its increment has nonnegative
inner-product pairing with every feasible displacement. -/
def GradientWithinMonotoneOn (Q : Set H) (f : H → ℝ) : Prop :=
  ∀ ⦃x y : H⦄, x ∈ Q → y ∈ Q →
    0 ≤ inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y)
