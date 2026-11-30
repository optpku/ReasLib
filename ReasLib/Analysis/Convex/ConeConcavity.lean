module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Convex.Cone.Basic

public section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- An ambient map `ξ : E₁ → E₂` is three times continuously differentiable and concave
with respect to the closed convex cone `K` on `Q₁` when `Q₁` is closed and convex,
`K` is closed, `ξ` is `C³` on `interior Q₁`, and the negated second within-domain
directional derivative belongs to `K` at every interior point and in every direction. -/
class IsThreeTimesContDiffConcaveOnWith
    (Q₁ : Set E₁) (K : ConvexCone ℝ E₂) (ξ : E₁ → E₂) : Prop
    extends Fact (IsClosed (K : Set E₂)) where
  /-- The domain set `Q₁` is closed. -/
  isClosed_domain : IsClosed Q₁
  /-- The domain set `Q₁` is convex. -/
  convex_domain : Convex ℝ Q₁
  /-- The map `ξ` is three times continuously differentiable on `interior Q₁`. -/
  contDiffOn : ContDiffOn ℝ 3 ξ (interior Q₁)
  /-- The negated second within-domain directional derivative of `ξ` belongs to `K` at every
  interior point of `Q₁`. -/
  neg_second_directional_derivative_mem {x : E₁} (hx : x ∈ interior Q₁) (h : E₁) :
      -iteratedFDerivWithin ℝ 2 ξ (interior Q₁) x (fun _ ↦ h) ∈ K

attribute [instance] IsThreeTimesContDiffConcaveOnWith.toFact

namespace IsThreeTimesContDiffConcaveOnWith

/-- At an interior point of `Q₁`, the negated ambient second Fréchet derivative of a
`C³` cone-concave map belongs to `K` when evaluated twice in the same direction. -/
theorem neg_iteratedFDeriv_two_mem
    {Q₁ : Set E₁} {K : ConvexCone ℝ E₂} {ξ : E₁ → E₂}
    (hξ : IsThreeTimesContDiffConcaveOnWith Q₁ K ξ)
    {x : E₁} (hx : x ∈ interior Q₁) (h : E₁) :
    -iteratedFDeriv ℝ 2 ξ x (fun _ ↦ h) ∈ K := by
  have hcontAt : ContDiffAt ℝ 3 ξ x :=
    hξ.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)
  have hcontAt₂ : ContDiffAt ℝ 2 ξ x :=
    hcontAt.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by decide : (2 : ℕ) ≤ 3)))
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv isOpen_interior.uniqueDiffOn hcontAt₂ hx]
  exact hξ.neg_second_directional_derivative_mem hx h

end IsThreeTimesContDiffConcaveOnWith
