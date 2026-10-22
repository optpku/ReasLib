module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The first-order linearization defect of an extended-real-valued function at an interior
effective-domain base point is its value difference minus the gradient pairing of its real-valued
representative with the displacement, computed in `EReal`. -/
def prox_gradient_linearization_defect (f : E → EReal) (x : E)
    (y : interior (effective_domain f)) : EReal :=
  f x - f (y : E) -
    (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal)

notation "ℓ[" f ", " x ", " y "]" => prox_gradient_linearization_defect f x y

/-- Evaluating the first-order linearization defect gives the extended-real value difference
minus the gradient pairing with the displacement. -/
@[simp] theorem prox_gradient_linearization_defect_eq
    (f : E → EReal) (x : E) (y : interior (effective_domain f)) :
    ℓ[f, x, y] =
      f x - f (y : E) -
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal) :=
  rfl

end

end
