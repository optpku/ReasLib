/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform quadratic remainder around a bounded set of base points -/

public section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {f : E → F}

/-- For a twice continuously differentiable map and bounded base points
there is a common constant bounding both the derivative and the quadratic
Taylor remainder for displacements of norm at most one. In particular the
estimate applies to trials of length at most `‖fderiv ℝ f x‖ / M`. -/
theorem ContDiff.exists_uniform_quadratic_remainder_of_isBounded
    (hf : ContDiff ℝ 2 f) (hs : Bornology.IsBounded s) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ M ∧
      ∀ h : E, ‖h‖ ≤ 1 → ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ M / 2 * ‖h‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E)
  let B := Metric.closedBall (0 : E) (R + 1)
  have hc : IsCompact B := isCompact_closedBall _ _
  have hv : Convex ℝ B := convex_closedBall _ _
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨G, hG⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨L, hL⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero hv hc
  let M := |G| + 2 * (L : ℝ) + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, hM, fun x hx => ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hx
  have hxB : x ∈ B := by
    simpa [B, Metric.mem_closedBall] using hxR.trans (lt_add_one _).le
  refine ⟨(hG x hxB).trans (by unfold M; linarith [le_abs_self G, L.coe_nonneg]), ?_⟩
  intro h hh
  have hyB : x + h ∈ B := by
    simpa [B, Metric.mem_closedBall] using
      (norm_add_le x h).trans (add_le_add hxR hh)
  have hbound (z) (hz : z ∈ segment ℝ x (x + h)) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M / 2 * ‖(x + h) - x‖ := by
    apply (lipschitzOnWith_iff_norm_sub_le.mp hL (hv.segment_subset hxB hyB hz) hxB).trans
    exact mul_le_mul (by unfold M; linarith [abs_nonneg G])
      (norm_sub_le_of_mem_segment hz) (norm_nonneg _) (by positivity)
  have hm := (convex_segment x (x + h)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by norm_num) z) hbound
    (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using hm

end
