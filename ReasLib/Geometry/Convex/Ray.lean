/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Affine rays

The affine ray from a point `x₀` in direction `d` consists of the points
`x₀ + t • d` with `t ≥ 0`. It is convex as the image of the nonnegative
half-line under an affine map. This includes the singleton ray with direction zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

namespace Set

variable {𝕜 : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- The ray starting at `x₀` in direction `d` is the affine image of `Set.Ici 0`
under the line map `t ↦ x₀ + t • d`. -/
def affineRay (𝕜 : Type*) [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] (x₀ d : V) : Set V :=
  AffineMap.lineMap x₀ (x₀ + d) '' Set.Ici (0 : 𝕜)

/-- A point belongs to the affine ray from `x₀` in direction `d` if and only if it is
`x₀ + t • d` for some nonnegative scalar `t`. -/
@[simp]
theorem mem_affineRay_iff {x₀ d x : V} :
    x ∈ affineRay 𝕜 x₀ d ↔ ∃ t : 𝕜, 0 ≤ t ∧ x = x₀ + t • d := by
  have lineMap_eq (t : 𝕜) : AffineMap.lineMap x₀ (x₀ + d) t = x₀ + t • d := by
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  rw [affineRay]
  constructor
  · rintro ⟨t, ht, htx⟩
    exact ⟨t, ht, htx.symm.trans (lineMap_eq t)⟩
  · rintro ⟨t, ht, hxt⟩
    exact ⟨t, ht, (lineMap_eq t).trans hxt.symm⟩

/-- The affine ray from any base point in any direction is convex. -/
theorem convex_affineRay (x₀ d : V) : Convex 𝕜 (affineRay 𝕜 x₀ d) := by
  simpa [affineRay] using (convex_Ici (𝕜 := 𝕜) (0 : 𝕜)).affine_image
    (AffineMap.lineMap x₀ (x₀ + d))

end Set
