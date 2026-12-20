/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Metric projection onto a set

A projection point attains the infimum distance to the set. This condition is
equivalent to membership in the set-valued metric projection, defined by minimizing
distance over the set. In a proper pseudometric space the projection onto a
nonempty closed set is nonempty. If the two points of a pair are equidistant
from the given point, both belong to its projection.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 7.
-/

open Metric

universe u

variable {E : Type u} [PseudoMetricSpace E]

/-- In a pseudometric space, a point `p ∈ Q` is a projection of `x` onto `Q` when its distance to `x`
realizes the distance `Metric.infDist x Q` from `x` to the set `Q`. -/
@[expose] public def IsProjectionPointOn (Q : Set E) (x p : E) : Prop :=
  p ∈ Q ∧ dist x p = infDist x Q

/-- A point is a projection of `x` onto `Q` exactly when it lies in `Q` and its distance to `x`
equals the infimum of the distance function on `Q`. -/
-- Proof sketch: if `p` is a projection point, then `p ∈ Q`, so `Q` is nonempty and
-- `Metric.isGLB_infDist` identifies `infDist x Q` with the infimum of `((dist x ·) '' Q)`;
-- conversely, the displayed equality is exactly the defining equality after rewriting that
-- infimum as `infDist x Q`.
public theorem isProjectionPointOn_iff_eq_sInf {Q : Set E} {x p : E} :
    IsProjectionPointOn Q x p ↔
      p ∈ Q ∧ dist x p = sInf ((dist x ·) '' Q) := by
  constructor <;> rintro ⟨hpQ, hp⟩
  · have hinf : IsGLB ((dist x ·) '' Q) (infDist x Q) :=
      Metric.isGLB_infDist ⟨p, hpQ⟩
    exact ⟨hpQ, hp.trans (hinf.csInf_eq ⟨_, ⟨p, hpQ, rfl⟩⟩).symm⟩
  · have hinf : IsGLB ((dist x ·) '' Q) (infDist x Q) :=
      Metric.isGLB_infDist ⟨p, hpQ⟩
    exact ⟨hpQ, hp.trans (hinf.csInf_eq ⟨_, ⟨p, hpQ, rfl⟩⟩)⟩

namespace Set

/-- The metric projection of `v` onto `X` is the set of all nearest points in `X`. -/
@[expose] public def metricProjection (X : Set E) (v : E) : Set E :=
  {u | u ∈ X ∧ IsMinOn (fun w ↦ dist w v) X u}

/-- Projection membership means feasibility and minimal distance among all points of `X`. -/
public lemma mem_metricProjection_iff (X : Set E) (u v : E) :
    u ∈ X.metricProjection v ↔ u ∈ X ∧ IsMinOn (fun w ↦ dist w v) X u := by
  -- Unfolding projection membership gives the defining conjunction.
  rfl

/-- A point belongs to the metric projection of `v` onto `X` exactly when it lies in `X`
and its distance to `v` equals `Metric.infDist v X`. -/
public theorem mem_metricProjection_iff_isProjectionPointOn {X : Set E} {u v : E} :
    u ∈ X.metricProjection v ↔ IsProjectionPointOn X v u := by
  rw [mem_metricProjection_iff, isMinOn_iff, IsProjectionPointOn]
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, le_antisymm ((Metric.le_infDist ⟨u, hu⟩).mpr ?_)
      (Metric.infDist_le_dist_of_mem hu)⟩
    intro w hw
    simpa only [dist_comm v u, dist_comm v w] using hmin w hw
  · rintro ⟨hu, hdist⟩
    refine ⟨hu, fun w hw ↦ ?_⟩
    rw [dist_comm u v, dist_comm w v, hdist]
    exact Metric.infDist_le_dist_of_mem hw

/-- In a proper pseudometric space, every point `v` has a nearest point in a nonempty closed
set `X`. -/
public lemma metricProjection_nonempty [ProperSpace E] (X : Set E) (v : E)
    (hNonempty : X.Nonempty) (hClosed : IsClosed X) : (X.metricProjection v).Nonempty := by
  -- Properness gives a feasible point attaining the infimum distance.
  obtain ⟨u, hu, hdist⟩ := hClosed.exists_infDist_eq_dist hNonempty v
  exact ⟨u, mem_metricProjection_iff_isProjectionPointOn.mpr ⟨hu, hdist.symm⟩⟩

/-- If `a` and `b` are equidistant from `v`, the metric projection of `v` onto
`{a, b}` is the whole pair. -/
public lemma metricProjection_pair_eq_of_dist_eq {a b v : E} (hdist : dist a v = dist b v) :
    ({a, b} : Set E).metricProjection v = {a, b} := by
  -- The common distance is attained by every member of the pair.
  have distOfMem (w : E) (hw : w ∈ ({a, b} : Set E)) : dist w v = dist b v := by
    rcases Set.mem_insert_iff.mp hw with hwa | hwb
    · rwa [hwa]
    · rw [Set.mem_singleton_iff.mp hwb]
  -- Thus every feasible point is a minimizer.
  ext u
  rw [Set.mem_metricProjection_iff, isMinOn_iff]
  refine ⟨And.left, fun hu ↦ ⟨hu, fun w hw ↦ ?_⟩⟩
  exact ((distOfMem u hu).trans (distOfMem w hw).symm).le

end Set
