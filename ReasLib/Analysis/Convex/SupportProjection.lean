/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportingHyperplane
public import ReasLib.Analysis.InnerProductSpace.Chebyshev

/-!
# Support points and metric projection

For a nonempty closed convex set in a real Hilbert space, the support points are
exactly the metric projections of points outside the set. Moving along a nonzero
supporting normal produces an exterior point with the prescribed projection.
Conversely, the residual of an exterior point gives a nonzero supporting normal
at its projection. The closure of the support points is the frontier of the set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 7.
-/

public section

open scoped InnerProductSpace

namespace Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H}

/-- The support points of a nonempty closed convex set `C` in a complete real inner product
space are exactly the metric projections onto `C` of points outside `C`. -/
theorem supportPoints_eq_projectionPoint_image_compl
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    supportPoints C =
      projectionPoint C (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) ''
        Cᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxC, u, hu, hsupport⟩ :=
      mem_supportPoints_iff_exists_nonzero_inner_sub_right_nonpos.mp hx
    -- A step in the supporting direction gives an exterior point projecting to x.
    refine ⟨x + u, ?_, ?_⟩
    · intro hxu
      have hnonpos := hsupport (x + u) hxu
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hnonpos
      exact (not_lt_of_ge hnonpos) (pow_pos (norm_pos_iff.mpr hu) 2)
    · symm
      apply (eq_projectionPoint_iff_of_nonempty_isClosed_convex
        hC_nonempty hC_closed hC_convex).mpr
      exact ⟨hxC, by simpa only [add_sub_cancel_left] using hsupport⟩
  · rintro ⟨y, hy, hproj⟩
    obtain ⟨hxC, hsupport⟩ := (eq_projectionPoint_iff_of_nonempty_isClosed_convex
      hC_nonempty hC_closed hC_convex).mp hproj.symm
    -- The residual of an exterior point is a nonzero supporting direction.
    have hresidual : y - x ≠ 0 := fun hzero ↦ hy ((sub_eq_zero.mp hzero).symm ▸ hxC)
    exact mem_supportPoints_iff_exists_nonzero_inner_sub_right_nonpos.mpr
      ⟨hxC, y - x, hresidual, hsupport⟩

/-- The closure of the support points of a nonempty closed convex set in a complete real
inner product space is its ambient frontier. -/
theorem closure_supportPoints_eq_frontier
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    closure (supportPoints C) = frontier C := by
  apply Subset.antisymm
  · exact closure_minimal supportPoints_subset_frontier isClosed_frontier
  · intro z hz
    rw [frontier_eq_closure_inter_closure] at hz
    have hzC : z ∈ C := by simpa only [hC_closed.closure_eq] using hz.1
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hz.2 ε hε
    -- Project the exterior approximant to obtain a support point near z.
    let p := projectionPoint C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) y
    refine ⟨p, ?_, ?_⟩
    · rw [supportPoints_eq_projectionPoint_image_compl hC_nonempty hC_closed hC_convex]
      exact ⟨y, hy, rfl⟩
    · have hle : ‖p - z‖ ≤ ‖y - z‖ :=
        projectionPoint_norm_sub_le_of_mem hC_nonempty hC_closed hC_convex y z hzC
      rw [dist_comm, dist_eq_norm]
      exact hle.trans_lt (by rwa [dist_comm, dist_eq_norm] at hdist)

end Set
