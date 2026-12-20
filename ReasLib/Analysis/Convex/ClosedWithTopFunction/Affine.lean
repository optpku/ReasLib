/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Affine pullbacks of closed convex functions

Precomposing a `WithTop ℝ`-valued function with a continuous affine map
preserves closedness and convexity on the inverse image of the original
constraint set. The constrained epigraph is pulled back by the affine map
on the domain together with the identity on the height coordinate. The
finite-dimensional forms also cover a linear map followed by a translation.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2nd ed., 2018), Chapter 3.
-/

public section

namespace ClosedConvexOn

section ContinuousAffineMap

variable {X Y : Type*}
variable [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
variable [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
variable {S : Set Y} {φ : Y → WithTop ℝ}

/-- If `φ` is closed and convex on `S`, then precomposing with a continuous affine map `g`
gives a function that is closed and convex on `g ⁻¹' S`. -/
theorem comp_continuousAffineMap
    (hφ : ClosedConvexOn S φ) (g : X →ᴬ[ℝ] Y) :
    ClosedConvexOn (g ⁻¹' S) (φ ∘ g) := by
  -- The constrained epigraph pulls back along `(x, t) ↦ (g x, t)`.
  -- Continuity preserves closedness under preimages, and affineness preserves convexity.
  let G : X × ℝ →ᴬ[ℝ] Y × ℝ := g.prodMap (ContinuousAffineMap.id ℝ ℝ)
  have hpreimage :
      constrainedEpigraph (g ⁻¹' S) (φ ∘ g) =
        G ⁻¹' constrainedEpigraph S φ := by
    ext p
    simp only [Set.mem_preimage, mem_constrainedEpigraph_iff, G,
      ContinuousAffineMap.prodMap_apply, ContinuousAffineMap.coe_id, id_eq, Function.comp_apply]
  refine ⟨fun x hx ↦ hφ.subset_withTopEffectiveDomain hx, ?_, ?_⟩
  · rw [hpreimage]
    exact hφ.isClosed_constrainedEpigraph.preimage G.continuous
  · rw [hpreimage]
    exact hφ.convex_constrainedEpigraph.affine_preimage G.toAffineMap

end ContinuousAffineMap

/-- If `φ` is closed and convex on `S ⊆ ℝᵐ` and `g : ℝⁿ → ℝᵐ` is affine, then
the pullback `x ↦ φ (g x)` is closed and convex on `g ⁻¹' S`. -/
theorem comp_affineMap
    {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    (hφ : ClosedConvexOn S φ)
    (g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ClosedConvexOn (g ⁻¹' S) (φ ∘ g) :=
  comp_continuousAffineMap hφ ⟨g, g.continuous_of_finiteDimensional⟩

/-- If a `WithTop ℝ`-valued function `φ` is closed and convex on `S ⊆ ℝᵐ`, then
`x ↦ φ (A x + b)` is closed and convex on the inverse image `{x ∈ ℝⁿ | A x + b ∈ S}`
for every linear map `A : ℝⁿ → ℝᵐ` and translation vector `b : ℝᵐ`. -/
theorem comp_linearMap_add
    {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    (hφ : ClosedConvexOn S φ)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    ClosedConvexOn {x : EuclideanSpace ℝ (Fin n) | A x + b ∈ S}
      (fun x ↦ φ (A x + b)) := by
  let g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) b
  have hg (x : EuclideanSpace ℝ (Fin n)) : g x = A x + b := by
    simp only [g, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      AffineMap.const_apply]
  simpa only [Set.preimage, Function.comp_def, hg] using hφ.comp_affineMap g

end ClosedConvexOn
