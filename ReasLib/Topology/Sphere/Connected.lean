/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Local path connectedness and path connectedness of spheres

The bundled topological sphere `TopCat.sphere n` is locally path connected in
every dimension. Its Euclidean unit sphere model inherits local path
connectedness from its manifold charts.

The theorem `TopCat.sphere.pathConnectedSpace_of_two_le` gives path connectedness
for `2 ≤ n` by transferring path connectedness of the unit sphere in
`(n + 1)`-dimensional Euclidean space along the homeomorphism to the bundled sphere.
-/

public section

open scoped TopCat EuclideanSpace

universe u

namespace TopCat.sphere

/-- The Euclidean unit sphere is locally path connected by its manifold charts. -/
private theorem modelLocallyPathConnectedSpace (n : ℕ) :
    LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _

/-- The bundled sphere `𝕊 n` is locally path connected in every dimension. -/
instance instLocallyPathConnectedSpace (n : ℕ) : LocallyPathConnectedSpace (TopCat.sphere.{u} n) := by
  let e : TopCat.sphere.{u} n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Homeomorph.ulift
  exact @Topology.IsOpenEmbedding.locallyPathConnectedSpace _ _ _ _
    (modelLocallyPathConnectedSpace n) e e.isOpenEmbedding

/-- The Euclidean unit sphere of dimension `n` is path connected when `2 ≤ n`. -/
private theorem modelPathConnectedSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    have hnat : 1 < n + 1 := by omega
    simpa only [Nat.cast_one] using
      (Nat.cast_lt.mpr hnat : (↑(1 : ℕ) : Cardinal) < ↑(n + 1))
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hdim (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (show 0 ≤ (1 : ℝ) from zero_le_one))

/-- The bundled sphere `𝕊 n` is path connected when `2 ≤ n`. -/
theorem pathConnectedSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (TopCat.sphere.{u} n) := by
  let e : TopCat.sphere.{u} n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Homeomorph.ulift
  exact @Function.Surjective.pathConnectedSpace _ _ _ _
    (modelPathConnectedSpace_of_two_le hn) e.symm e.symm.surjective e.symm.continuous

end TopCat.sphere
