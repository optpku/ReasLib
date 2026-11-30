module

public import Mathlib.Basic.NNReal.Defs

@[expose] public section

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}

/-- The composed barrier on the product space evaluates the outer function `Φ` at
`(ξ x, z)` and adds the inner function `F x` weighted by the cube of the
nonnegative compatibility parameter `β`. -/
def coneCompositionBarrier
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal) : E₁ × E₃ → ℝ :=
  fun p ↦ Φ (ξ p.1, p.2) + ((β : ℝ) ^ 3) * F p.1

/-- At `(x, z)`, the composed barrier is `Φ (ξ x, z) + (β : ℝ)^3 * F x`. -/
@[simp] theorem coneCompositionBarrier_apply
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal) (x : E₁) (z : E₃) :
    coneCompositionBarrier F Φ ξ β (x, z) = Φ (ξ x, z) + ((β : ℝ) ^ 3) * F x :=
  rfl
