/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lipschitz maps on two closed pieces of a convex set

The optimal general constant is the maximum of the two constants. A segment
joining points in different pieces meets the overlap, and its lengths add.
No regularity of the interface is assumed.
-/

public section

open Set Metric
open scoped NNReal ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace X]
  {s t U : Set E} {f g : E → X} {K L : ℝ≥0}

theorem edist_add_edist_of_mem_segment {x y z : E} (h : z ∈ segment ℝ x y) :
    edist x z + edist z y = edist x y := by
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    dist_add_dist_of_mem_segment h]

namespace LipschitzOnWith

theorem of_isClosed_cover (hU : Convex ℝ U) (hs : IsClosed s) (ht : IsClosed t)
    (hcover : U ⊆ s ∪ t) (hf : LipschitzOnWith K f (U ∩ s)) (hg : LipschitzOnWith K f (U ∩ t)) :
    LipschitzOnWith K f U := by
  have hcross {x y : E} (hx : x ∈ U ∩ s) (hy : y ∈ U ∩ t) :
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y := by
    have hseg := hU.segment_subset hx.1 hy.1
    obtain ⟨z, hz, hzs, hzt⟩ := isPreconnected_closed_iff.mp
      (convex_segment x y).isPreconnected s t hs ht (hseg.trans hcover)
      ⟨x, left_mem_segment ℝ x y, hx.2⟩ ⟨y, right_mem_segment ℝ x y, hy.2⟩
    rw [← edist_add_edist_of_mem_segment hz, mul_add]
    exact (edist_triangle _ (f z) _).trans (add_le_add (hf hx ⟨hseg hz, hzs⟩)
      (hg ⟨hseg hz, hzt⟩ hy))
  intro x hx y hy
  rcases hcover hx with hxs | hxt <;> rcases hcover hy with hys | hyt
  · exact hf ⟨hx, hxs⟩ ⟨hy, hys⟩
  · exact hcross ⟨hx, hxs⟩ ⟨hy, hyt⟩
  · rw [edist_comm, edist_comm x]
    exact hcross ⟨hy, hys⟩ ⟨hx, hxt⟩
  · exact hg ⟨hx, hxt⟩ ⟨hy, hyt⟩

theorem piecewise_of_eqOn_frontier [DecidablePred (· ∈ s)] (hU : Convex ℝ U)
    (hf : LipschitzOnWith K f (U ∩ closure s)) (hg : LipschitzOnWith L g (U ∩ closure sᶜ))
    (he : EqOn f g (U ∩ frontier s)) :
    LipschitzOnWith (max K L) (s.piecewise f g) U := by
  have hcover : U ⊆ closure s ∪ closure sᶜ := fun x _ =>
    (em (x ∈ s)).imp (fun h => subset_closure h) (fun h => subset_closure (show x ∈ sᶜ from h))
  rw [frontier_eq_closure_inter_closure] at he
  refine of_isClosed_cover hU isClosed_closure isClosed_closure hcover ?_ ?_
  · have eq : EqOn (s.piecewise f g) f (U ∩ closure s) := by
      intro x hx
      by_cases h : x ∈ s
      · exact piecewise_eq_of_mem _ _ _ h
      · exact (piecewise_eq_of_notMem _ _ _ h).trans
          (he ⟨hx.1, hx.2, subset_closure (show x ∈ sᶜ from h)⟩).symm
    intro x hx y hy
    rw [eq hx, eq hy]
    exact (hf.weaken (le_max_left K L)) hx hy
  · have eq : EqOn (s.piecewise f g) g (U ∩ closure sᶜ) := by
      intro x hx
      by_cases h : x ∈ s
      · exact (piecewise_eq_of_mem _ _ _ h).trans (he ⟨hx.1, subset_closure h, hx.2⟩)
      · exact piecewise_eq_of_notMem _ _ _ h
    intro x hx y hy
    rw [eq hx, eq hy]
    exact (hg.weaken (le_max_right K L)) hx hy

theorem piecewise_closedBall {c : E} {r : ℝ} [DecidablePred (· ∈ closedBall c r)]
    (hU : Convex ℝ U) (hf : LipschitzOnWith K f (U ∩ closedBall c r))
    (hg : LipschitzOnWith L g (U ∩ {x | r ≤ dist x c})) (he : EqOn f g (U ∩ sphere c r)) :
    LipschitzOnWith (max K L) ((closedBall c r).piecewise f g) U := by
  have hs : closure (closedBall c r)ᶜ ⊆ {x | r ≤ dist x c} :=
    closure_minimal (fun x hx => (not_le.mp (show ¬dist x c ≤ r from hx)).le) (isClosed_le continuous_const (by fun_prop))
  exact piecewise_of_eqOn_frontier hU (by rwa [isClosed_closedBall.closure_eq])
    (hg.mono (inter_subset_inter_right _ hs)) (he.mono
      (inter_subset_inter_right _ frontier_closedBall_subset_sphere))

end LipschitzOnWith

theorem LipschitzWith.piecewise_closedBall {c : E} {r : ℝ} [DecidablePred (· ∈ closedBall c r)]
    (hf : LipschitzOnWith K f (closedBall c r)) (hg : LipschitzOnWith L g {x | r ≤ dist x c})
    (he : EqOn f g (sphere c r)) :
    LipschitzWith (max K L) ((closedBall c r).piecewise f g) :=
  lipschitzOnWith_univ.mp (LipschitzOnWith.piecewise_closedBall (convex_univ : Convex ℝ (univ : Set E))
    (hf.mono inter_subset_right) (hg.mono inter_subset_right) (he.mono inter_subset_right))

/-- A compactly supported locally Lipschitz function is globally Lipschitz.
The constant on any closed ball containing its support in the interior suffices. -/
theorem LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport
    [ProperSpace E] {Y : Type*} [PseudoMetricSpace Y] [Zero Y] {u : E → Y}
    (hu : LocallyLipschitz u) (hc : HasCompactSupport u) :
    ∃ C, LipschitzWith C u := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_ball 0
  obtain ⟨C, hC⟩ := hu.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) r)
  have hz {x : E} (hx : r ≤ dist x 0) : u x = 0 :=
    Function.support_subset_iff'.mp (fun _ h => hr (subset_tsupport u h)) x hx.not_gt
  refine ⟨C, lipschitzOnWith_univ.mp (LipschitzOnWith.of_isClosed_cover convex_univ
    isClosed_closedBall (isClosed_le continuous_const (continuous_id.dist continuous_const))
    (fun x _ => le_total (dist x 0) r) (hC.mono inter_subset_right) ?_)⟩
  intro x hx y hy
  rw [hz (x := x) hx.2, hz (x := y) hy.2, edist_self]
  exact bot_le
