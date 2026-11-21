module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import ReasLib.Analysis.Convex.Compactness

public section

namespace WeakSpace

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

-- Proof sketch: transport the family to `WeakSpace ℝ 𝓗`, where each image
-- `(toWeakSpace ℝ 𝓗) '' C i` is compact and convex. The canonical linear map
-- commutes with convex hulls, so compactness of the transported hull suffices.
/-- The convex hull of a finite family of weakly compact convex subsets of a real inner product
space is compact in the canonical weak topology, represented by `WeakSpace ℝ 𝓗`. -/
theorem isCompact_image_convexHull_iUnion_of_finite
    {ι : Type*} [Finite ι] (C : ι → Set 𝓗) (hconv : ∀ i, Convex ℝ (C i))
    (hweaklyCompact : ∀ i, IsCompact ((toWeakSpace ℝ 𝓗) '' C i)) :
    IsCompact ((toWeakSpace ℝ 𝓗) '' convexHull ℝ (⋃ i, C i)) := by
  classical
  -- Transport convexity to the weak space via the canonical linear map.
  have hconvWeak : ∀ i, Convex ℝ ((toWeakSpace ℝ 𝓗) '' C i) := by
    intro i
    exact (hconv i).linear_image (toWeakSpace ℝ 𝓗).toLinearMap
  -- The canonical map to `WeakSpace` commutes with convex hull and finite unions.
  have himage :
      (toWeakSpace ℝ 𝓗) '' convexHull ℝ (⋃ i, C i) =
        convexHull ℝ (⋃ i, (toWeakSpace ℝ 𝓗) '' C i) := by
    simpa [Set.image_iUnion] using
      (LinearMap.image_convexHull (toWeakSpace ℝ 𝓗).toLinearMap (⋃ i, C i))
  rw [himage]
  exact isCompact_convexHull_iUnion_of_finite
    (fun i ↦ (toWeakSpace ℝ 𝓗) '' C i) hconvWeak hweaklyCompact

end WeakSpace
