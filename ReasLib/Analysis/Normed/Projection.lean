/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import ReasLib.Analysis.MetricSpace.Projection

/-!
# Nearest-point projections in normed spaces

The set-valued projection `P[C] x` consists of the points of `C` whose distance
to `x` attains the infimum over `C`. It is the singleton `{x}` when `x ∈ C`,
and restricting the feasible set preserves the projection when the restriction
keeps all the minimizers.

In a proper normed space every nonempty closed set admits nearest points.
Strict convexity of the norm ensures uniqueness on convex sets.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- A point `u` lies in the metric projection of `v` onto `X` exactly when it belongs to `X`
and minimizes `w ↦ ‖w - v‖` over `X`. -/
lemma Set.mem_metricProjection_iff_norm (X : Set E) (u v : E) :
    u ∈ X.metricProjection v ↔ u ∈ X ∧ IsMinOn (fun w ↦ ‖w - v‖) X u := by
  simpa only [dist_eq_norm] using X.mem_metricProjection_iff u v

/-- The set-valued projection mapping `P_C` sends `x` to the points of `C` minimizing
`y ↦ ‖y - x‖` over `C`. -/
def projection_mapping (C : Set E) : E → Set E :=
  fun x ↦ {y | y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y}

notation (name := reasLibNormedProjectionTerm) (priority := low) "P[" C "]" => projection_mapping C

-- Proof sketch: unfold `projection_mapping`; membership in `P[C] x` is definitionally the
-- conjunction that `y ∈ C` and that `y` minimizes the distance from `x` over `C`.
/-- A point `y` belongs to `P[C] x` exactly when `y ∈ C` and it minimizes the distance from `x`
over `C`. -/
@[simp]
theorem mem_projection_mapping_iff {C : Set E} {x y : E} :
    y ∈ P[C] x ↔ y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y :=
  Iff.rfl

/-- If `x` belongs to `C`, its projection set onto `C` is the singleton `{x}`. -/
theorem projection_mapping_eq_singleton_of_mem {C : Set E} {x : E} (hx : x ∈ C) :
    P[C] x = {x} := by
  ext y
  rw [mem_projection_mapping_iff, isMinOn_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hy⟩
    have hy_le : ‖y - x‖ ≤ 0 := by simpa using hy x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hy_le (norm_nonneg _)))
  · rintro rfl
    refine ⟨hx, ?_⟩
    intro z hz
    simp

/-- A point belongs to the projection set of `x` onto `C` exactly when it lies in `C` and its
distance from `x` is at most that of every point of `C`. -/
theorem mem_projection_mapping_iff_norm_le {C : Set E} {x y : E} :
    y ∈ P[C] x ↔ y ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖ := by
  rw [mem_projection_mapping_iff, isMinOn_iff]

/-- A point of `C` whose distance from `x` is at most that of every point of `C` belongs to the
projection set of `x` onto `C`. -/
theorem mem_projection_mapping_of_mem_of_norm_le {C : Set E} {x y : E} (hy : y ∈ C)
    (hmin : ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖) : y ∈ P[C] x :=
  mem_projection_mapping_iff_norm_le.mpr ⟨hy, hmin⟩

/-- A point in the projection set of `x` onto `C` minimizes `z ↦ ‖z - x‖` on `C`. -/
theorem isMinOn_of_mem_projection_mapping {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    IsMinOn (fun z ↦ ‖z - x‖) C y :=
  (mem_projection_mapping_iff.mp hy).2

/-- If the distances from `x` and `x'` induce the same pairwise comparisons on `D`,
then their projection sets onto `D` agree. -/
theorem projection_mapping_eq_of_pairwise_norm_comparison
    (D : Set E) (x x' : E)
    (hcmp : ∀ {y z : E}, y ∈ D → z ∈ D →
      (‖y - x‖ ≤ ‖z - x‖ ↔ ‖y - x'‖ ≤ ‖z - x'‖)) :
    P[D] x = P[D] x' := by
  ext y
  rw [mem_projection_mapping_iff, mem_projection_mapping_iff]
  constructor
  · rintro ⟨hyD, hyMin⟩
    refine ⟨hyD, ?_⟩
    rw [isMinOn_iff] at hyMin ⊢
    intro z hz
    exact (hcmp hyD hz).mp (hyMin z hz)
  · rintro ⟨hyD, hyMin⟩
    refine ⟨hyD, ?_⟩
    rw [isMinOn_iff] at hyMin ⊢
    intro z hz
    exact (hcmp hyD hz).mpr (hyMin z hz)

/-- Every point in the projection set `P[C] x` belongs to `C`. -/
theorem mem_of_mem_projection_mapping {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    y ∈ C :=
  (mem_projection_mapping_iff.mp hy).1

/-- Any point in `P[C] x` realizes the infimum distance from `x` to `C`. -/
theorem norm_eq_iInf_of_mem_projection_mapping {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    ‖x - y‖ = ⨅ z : C, ‖x - z‖ := by
  have hyC : y ∈ C := mem_of_mem_projection_mapping hy
  have hyMin : IsMinOn (fun z ↦ ‖z - x‖) C y := (mem_projection_mapping_iff.mp hy).2
  simpa [norm_sub_rev] using (IsMinOn.iInf_eq hyC hyMin).symm

/-- A point is in the projection set of `x` onto `C` exactly when it lies in `C` and realizes
the infimum distance from `x` to `C`. -/
theorem mem_projection_mapping_iff_mem_norm_eq_iInf {C : Set E} {x y : E} :
    y ∈ P[C] x ↔ y ∈ C ∧ ‖x - y‖ = ⨅ z : C, ‖x - z‖ := by
  constructor
  · intro hy
    exact ⟨mem_of_mem_projection_mapping hy, norm_eq_iInf_of_mem_projection_mapping hy⟩
  · rintro ⟨hy, hdist⟩
    refine mem_projection_mapping_of_mem_of_norm_le hy fun z hz ↦ ?_
    have hbounded : BddBelow (Set.range fun w : C ↦ ‖x - w‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact norm_nonneg _
    calc
      ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
      _ = ⨅ w : C, ‖x - w‖ := hdist
      _ ≤ ‖x - z‖ := ciInf_le hbounded ⟨z, hz⟩
      _ = ‖z - x‖ := norm_sub_rev _ _

/-- If `x` has a projection onto `C` and every such projection point already lies in `D`, then
restricting `C` to `D ∩ C` does not change the projection set. -/
theorem projection_mapping_inter_eq_of_projection_mapping_subset
    (C D : Set E) (x : E)
    (hproj_nonempty : (P[C] x).Nonempty)
    (hproj_subset : P[C] x ⊆ D) :
    P[D ∩ C] x = P[C] x := by
  rcases hproj_nonempty with ⟨p, hp_proj_mem⟩
  have hpD : p ∈ D := hproj_subset hp_proj_mem
  rw [mem_projection_mapping_iff] at hp_proj_mem
  have hp_inter : p ∈ P[D ∩ C] x := by
    rw [mem_projection_mapping_iff]
    refine ⟨⟨hpD, hp_proj_mem.1⟩, ?_⟩
    simpa [Set.inter_comm] using hp_proj_mem.2.inter D
  ext y
  constructor
  · intro hy
    have hyC : y ∈ C := (mem_of_mem_projection_mapping hy).2
    have hy_eq : ‖x - y‖ = ‖x - p‖ := by
      rw [norm_eq_iInf_of_mem_projection_mapping hy]
      rw [norm_eq_iInf_of_mem_projection_mapping hp_inter]
    rw [mem_projection_mapping_iff, isMinOn_iff]
    refine ⟨hyC, ?_⟩
    intro z hz
    have hp_le : ‖p - x‖ ≤ ‖z - x‖ := by
      simpa [norm_sub_rev] using (isMinOn_iff.mp hp_proj_mem.2) z hz
    simpa [norm_sub_rev, hy_eq] using hp_le
  · intro hy
    rw [mem_projection_mapping_iff] at hy ⊢
    refine ⟨⟨hproj_subset ?_, hy.1⟩, ?_⟩
    · exact hy
    · rw [isMinOn_iff] at hy ⊢
      intro z hz
      exact hy.2 z hz.2

/-- In a proper normed additive group, every nonempty closed set has a nonempty projection set. -/
theorem projection_mapping_nonempty_of_nonempty_isClosed [ProperSpace E]
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (x : E) :
    (P[C] x).Nonempty := by
  obtain ⟨y, hyC, hyinf⟩ := hC_closed.exists_infDist_eq_dist hC_nonempty x
  refine ⟨y, ?_⟩
  rw [mem_projection_mapping_iff, isMinOn_iff]
  refine ⟨hyC, ?_⟩
  intro z hz
  have hz' : Metric.infDist x C ≤ dist x z := Metric.infDist_le_dist_of_mem hz
  simpa [dist_eq_norm, dist_comm, hyinf, norm_sub_rev] using hz'

/-- The metric projection onto a convex set in a strictly convex real normed space
contains at most one point. -/
lemma Set.metricProjection_subsingleton_of_convex [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {X : Set E} {v : E} (hConvex : Convex ℝ X) : (X.metricProjection v).Subsingleton := by
  intro u hu w hw
  by_contra hne
  -- Both minimizers lie in the closed ball of optimal radius.
  obtain ⟨huX, huDist⟩ := Set.mem_metricProjection_iff_isProjectionPointOn.mp hu
  obtain ⟨hwX, hwDist⟩ := Set.mem_metricProjection_iff_isProjectionPointOn.mp hw
  have huBall := Metric.mem_closedBall'.mpr huDist.le
  have hwBall := Metric.mem_closedBall'.mpr hwDist.le
  -- The midpoint is feasible by convexity and strictly closer by strict convexity.
  have hHalf : 0 < (1 / 2 : ℝ) := one_half_pos
  have hMidX := hConvex huX hwX hHalf.le hHalf.le (add_halves 1)
  have hMidBall := combo_mem_ball_of_ne huBall hwBall hne hHalf hHalf (add_halves 1)
  exact (not_lt_of_ge (Metric.infDist_le_dist_of_mem hMidX)) (Metric.mem_ball'.mp hMidBall)

/-- In a proper strictly convex real normed space, every point `v` has exactly one nearest
point in a nonempty closed convex set `X`. -/
lemma Set.metricProjection_existsUnique [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [ProperSpace E]
    (X : Set E) (v : E) (hNonempty : X.Nonempty) (hClosed : IsClosed X)
    (hConvex : Convex ℝ X) : ∃! u, u ∈ X.metricProjection v := by
  -- Combine attainment with the at-most-one result for convex sets.
  obtain ⟨u, hu⟩ := X.metricProjection_nonempty v hNonempty hClosed
  exact ⟨u, hu, fun _ hw ↦ Set.metricProjection_subsingleton_of_convex hConvex hw hu⟩
