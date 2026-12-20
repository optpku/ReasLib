/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.TangentCone.Convex
public import ReasLib.Analysis.Convex.NormalCone.Inward

/-!
# Polarity of tangent and inward normal cones

At a point of a convex set in a real Hilbert space, a direction belongs to
the positive tangent cone exactly when it pairs nonnegatively with every
inward normal. The proof identifies the inward normals with the inner dual
of the closed conical hull of feasible displacements and applies bipolarity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 1.3.1.
-/

public section

open ProperCone
open scoped Pointwise Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At a point `xBar ∈ Q` of a convex set `Q` in a complete real inner-product space, a
direction `p` belongs to the positive tangent cone exactly when `inner ℝ g p` is nonnegative
for every inward normal `g` at `xBar`. The positive tangent cone is the closure of the
pointed conical hull of the feasible displacements `Q -ᵥ {xBar}`, and the inward normal cone
is the inner dual of those displacements. -/
theorem mem_tangentCone_iff {Q : Set E} {xBar p : E}
    (hQ_convex : Convex ℝ Q) (hxBar : xBar ∈ Q) :
    p ∈ posTangentConeAt Q xBar ↔
      ∀ g ∈ inwardNormalCone Q xBar, 0 ≤ inner ℝ g p := by
  let S : Set E := Q -ᵥ ({xBar} : Set E)
  have hposTangentConeAt :
      posTangentConeAt Q xBar = closure ((PointedCone.hull ℝ S : Set E)) := by
    simpa [S] using
      posTangentConeAt_eq_closure_pointedConeHull_vsub_singleton Q hQ_convex xBar hxBar
  have hnormal :
      innerDual (closure ((PointedCone.hull ℝ S : Set E))) = inwardNormalCone Q xBar := by
    ext g
    change g ∈ innerDual (closure ((PointedCone.hull ℝ S : Set E))) ↔ g ∈ innerDual S
    constructor
    · intro hg
      exact fun x hx ↦ hg <| subset_closure <| PointedCone.subset_hull hx
    · intro hg
      rw [mem_innerDual] at hg ⊢
      intro x hx
      let G : ProperCone ℝ E := innerDual ({g} : Set E)
      have hS : S ⊆ (G : Set E) := by
        intro y hy
        simpa [G, mem_innerDual, real_inner_comm] using hg hy
      have hhull : (PointedCone.hull ℝ S : Set E) ⊆ G := Submodule.span_le.mpr hS
      simpa [G, mem_innerDual, real_inner_comm] using
        (G.isClosed.closure_subset_iff.2 hhull) hx
  change p ∈ posTangentConeAt Q xBar ↔ p ∈ innerDual (inwardNormalCone Q xBar : Set E)
  rw [hposTangentConeAt, ← hnormal]
  let C : ProperCone ℝ E := ⟨(PointedCone.hull ℝ S).closure, isClosed_closure⟩
  change p ∈ C ↔ p ∈ innerDual (innerDual (C : Set E) : Set E)
  rw [innerDual_innerDual C]
