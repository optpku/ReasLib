module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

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

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → EReal}

/-- If an extended-real-valued function never takes the value `⊥`, its first-order
linearization defect vanishes at each base point in the interior of its effective domain. -/
lemma prox_gradient_linearization_defect_self
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (x : interior (effective_domain f)) :
    ℓ[f, (x : E), x] = 0 := by
  have hx_ne_top : f (x : E) ≠ ⊤ := (mem_effective_domain.mp (interior_subset x.2)).ne
  simp only [prox_gradient_linearization_defect_eq, sub_self (x : E), inner_zero_right,
    EReal.coe_zero, sub_zero, EReal.sub_self hx_ne_top (hf_ne_bot _)]

end

end
