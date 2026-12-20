/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! # Variational inequalities for projections and proximal points

The two bounds obtained by testing each point against the other need only
sum to a nonpositive number. For projections each bound is zero. For proximal
points the two function differences cancel.
-/

public section

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x y p q : E} {C : Set E}

/-- A bound on the sum of the two residual pairings gives firm nonexpansiveness. -/
theorem norm_sub_sq_le_inner_sub_of_residuals
    (h : inner ℝ (x - p) (q - p) + inner ℝ (y - q) (p - q) ≤ 0) :
    ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at h ⊢
  linarith

/-- Two points satisfying the projection inequalities for the same input coincide. -/
theorem eq_of_projection_inequalities
    (hp : inner ℝ (x - p) (q - p) ≤ 0) (hq : inner ℝ (x - q) (p - q) ≤ 0) : p = q := by
  have h := norm_sub_sq_le_inner_sub_of_residuals (add_nonpos hp hq)
  rw [sub_self, inner_zero_left] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - q)]))

/-- Characterize a nearest point using the residual in the first inner-product slot. -/
theorem norm_sub_eq_infDist_iff_inner_nonpos (hC : Convex ℝ C) (hp : p ∈ C) :
    ‖x - p‖ = Metric.infDist x C ↔ ∀ z ∈ C, inner ℝ (x - p) (z - p) ≤ 0 := by
  rw [Metric.infDist_eq_iInf]
  simpa only [dist_eq_norm] using (norm_eq_iInf_iff_real_inner_le_zero (u := x) hC hp)

/-- Completeness of the subset suffices for existence and uniqueness. -/
theorem existsUnique_nearestPoint (hne : C.Nonempty) (hc : IsComplete C)
    (hC : Convex ℝ C) (x : E) : ∃! p, p ∈ C ∧ ‖x - p‖ = Metric.infDist x C := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hC x
  have h : ‖x - p‖ = Metric.infDist x C := by
    rw [Metric.infDist_eq_iInf]
    simpa only [dist_eq_norm] using hmin
  refine ⟨p, ⟨hp, h⟩, fun q hq ↦ eq_of_projection_inequalities
    ((norm_sub_eq_infDist_iff_inner_nonpos hC hq.1).mp hq.2 p hp)
    ((norm_sub_eq_infDist_iff_inner_nonpos hC hp).mp h q hq.1)⟩

end InnerProductSpace
