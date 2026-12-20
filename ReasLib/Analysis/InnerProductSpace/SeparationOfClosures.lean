/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.SupportingHyperplane
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Supporting inequalities for closures of convex sets

In a finite-dimensional real inner product space, a point outside a nonempty
convex set admits a nonzero normal whose inner product with each displacement
from the point to the closure is nonpositive. A frontier point admits a
supporting hyperplane, and a point outside the closure admits strict separation
from the closure.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 1.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point outside a nonempty convex set anchors a nonzero supporting inequality on its closure. -/
theorem exists_supporting_normal_of_notMem
    (S : Set E) (hS_nonempty : S.Nonempty) (hS_convex : Convex ℝ S)
    (xbar : E) (hxbar : xbar ∉ S) :
    ∃ p : E, p ≠ 0 ∧ ∀ x ∈ closure S, ⟪p, x - xbar⟫ ≤ (0 : ℝ) := by
  by_cases hxbar_closure : xbar ∈ closure S
  · have hxbar_frontier : xbar ∈ frontier S := by
      rw [frontier, mem_sdiff]
      exact ⟨hxbar_closure, fun hx ↦ hxbar (interior_subset hx)⟩
    obtain ⟨p, hp, hp_supports⟩ :=
      exists_supporting_normal_on_closure S hS_convex xbar hxbar_frontier
    refine ⟨p, hp, ?_⟩
    intro x hx
    have hx_halfspace := mem_halfSpace_iff.mp (hp_supports hx)
    simpa only [inner_sub_right, sub_nonpos] using hx_halfspace
  · obtain ⟨f, α, hclosure_lt, hαxbar⟩ :=
      geometric_hahn_banach_closed_point hS_convex.closure isClosed_closure hxbar_closure
    let p : E := (InnerProductSpace.toDual ℝ E).symm f
    have hp : p ≠ 0 := by
      intro hp
      have hf : f = 0 := by
        simpa [p] using congrArg (InnerProductSpace.toDual ℝ E) hp
      rcases hS_nonempty with ⟨x, hx⟩
      have hx' : (0 : ℝ) < α := by
        simpa [hf] using hclosure_lt x (subset_closure hx)
      have hxbar' : α < 0 := by
        simpa [hf] using hαxbar
      linarith
    refine ⟨p, hp, ?_⟩
    intro x hx
    have hx_lt : ⟪p, x⟫ < ⟪p, xbar⟫ := by
      have hx_lt' : f x < f xbar := (hclosure_lt x hx).trans hαxbar
      simpa [p, InnerProductSpace.toDual_symm_apply] using hx_lt'
    simpa [inner_sub_right, sub_nonpos] using hx_lt.le

end InnerProductSpace
