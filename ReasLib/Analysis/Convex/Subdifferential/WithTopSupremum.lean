/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Analysis.Convex.Hull

/-!
# Subgradients of pointwise suprema

At a finite feasible point, any subgradient of an active slice on the original
constraint set is a subgradient of the pointwise supremum on its finite feasible
domain. The same inclusion holds for the convex hull of the union of all active
slices' constrained subdifferentials.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

public section

open scoped WithTopConvexAnalysis

universe u v

namespace WithTopConvexAnalysis

variable {ι : Type u} {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a finite point `x ∈ Q` of the pointwise supremum, a subgradient on `Q` of an active
slice is a subgradient of the supremum on its finite-value domain inside `Q`. -/
theorem mem_constrainedSubdifferential_pointwiseSupremumOn_of_active
    {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E} {y : ι} {g : E}
    (hx : x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ)
    (hy : y ∈ pointwiseSupremumOnActiveIndices Δ φ x)
    (hg : g ∈ ∂[Q] (fun z ↦ φ z y) (x)) :
    g ∈ ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x) := by
  rcases mem_pointwiseSupremumOnActiveIndices_iff.mp hy with ⟨hyΔ, hyactive⟩
  rcases mem_constrainedSubdifferential_iff.mp hg with ⟨_, _, hsubgrad⟩
  refine mem_constrainedSubdifferential_iff.mpr
    ⟨hx, (mem_pointwiseSupremumOnEffectiveDomain_iff.mp hx).2, ?_⟩
  intro z hz
  have hzQ := (mem_pointwiseSupremumOnEffectiveDomain_iff.mp hz).1
  calc
    pointwiseSupremumOn Δ φ z ≥ φ z y := ClosedConvexOn.slice_le_pointwiseSupremumOn hyΔ
    _ ≥ φ x y + (inner ℝ g (z - x) : WithTop ℝ) := hsubgrad hzQ
    _ = pointwiseSupremumOn Δ φ x + (inner ℝ g (z - x) : WithTop ℝ) := by rw [hyactive]

/-- At a finite point `x ∈ Q` of the pointwise supremum, the convex hull of the union of the
active slices' subdifferentials on `Q` lies in the supremum's subdifferential on its finite-value
domain inside `Q`. -/
theorem convexHull_activeSubdifferentials_subset_pointwiseSupremumOn
    {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E}
    (hx : x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ) :
    convexHull ℝ
        (⋃ y ∈ pointwiseSupremumOnActiveIndices Δ φ x, ∂[Q] (fun z ↦ φ z y) (x)) ⊆
      ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x) := by
  -- Each active-slice subgradient lies in the convex target subdifferential.
  refine convexHull_min ?_ convex_constrainedSubdifferential
  intro g hg
  rcases Set.mem_iUnion.mp hg with ⟨y, hg⟩
  rcases Set.mem_iUnion.mp hg with ⟨hy, hg⟩
  exact mem_constrainedSubdifferential_pointwiseSupremumOn_of_active hx hy hg

end WithTopConvexAnalysis
