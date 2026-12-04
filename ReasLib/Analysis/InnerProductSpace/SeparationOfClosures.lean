module

public import ReasLib.Analysis.InnerProductSpace.SupportingHyperplane
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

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
