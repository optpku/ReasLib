module

public import Mathlib.Geometry.Convex.Cone.Basic

@[expose] public section

universe u v w uR

variable {R : Type uR}
variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
variable [Semiring R] [PartialOrder R]
variable [AddCommGroup E₂] [SMul R E₂]

/-- The feasible set obtained by composing `Q₂` with the cone-order domination relation
induced by `ξ` and `K` on the domain `Q₁`. -/
def coneCompositionFeasibleSet
    (Q₁ : Set E₁) (K : ConvexCone R E₂) (ξ : E₁ → E₂)
    (Q₂ : Set (E₂ × E₃)) : Set (E₁ × E₃) :=
  { p | ∃ y : E₂, p.1 ∈ Q₁ ∧ ξ p.1 - y ∈ K ∧ (y, p.2) ∈ Q₂ }

/-- A pair `p` lies in `coneCompositionFeasibleSet Q₁ K ξ Q₂` exactly when there exists
`y : E₂` with `p.1 ∈ Q₁`, `ξ p.1 - y ∈ K`, and `(y, p.2) ∈ Q₂`. -/
@[simp] theorem mem_coneCompositionFeasibleSet_iff
    (Q₁ : Set E₁) (K : ConvexCone R E₂) (ξ : E₁ → E₂)
    (Q₂ : Set (E₂ × E₃)) {p : E₁ × E₃} :
    p ∈ coneCompositionFeasibleSet Q₁ K ξ Q₂ ↔
      ∃ y : E₂, p.1 ∈ Q₁ ∧ ξ p.1 - y ∈ K ∧ (y, p.2) ∈ Q₂ :=
  Iff.rfl
