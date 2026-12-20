/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Topology.MetricSpace.Projection
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.NormNum

/-!
# Best approximations in the sup-norm plane

The horizontal segment `[-1, 1] × {0}` is proximinal in the sup-norm plane.
Clamping the first coordinate to `[-1, 1]` gives a nearest point on the
segment for every point in the plane. Every point on the segment is a
nearest point to `(0, 1)`, so this proximinal set fails the uniqueness
condition for a Chebyshev set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 3.
-/

universe u

namespace Metric

/-- The left endpoint of the real interval `[-1, 1]` is at most its right endpoint. -/
private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by
  norm_num

/-- The horizontal segment `{(t, 0) | t ∈ [-1, 1]}` in the universe lift of the real plane. -/
private def horizontalSegment : Set (ULift.{u} (ℝ × ℝ)) :=
  {p | p.down.2 = 0 ∧ p.down.1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Clamp a real number to the closed interval `[-1, 1]`, returning a point of the interval. -/
private noncomputable def clampToSegment : ℝ → Set.Icc (-1 : ℝ) 1 :=
  Set.projIcc (-1 : ℝ) 1 neg_one_le_one

/-- A point of `C` that is no farther from `x` than any other point of `C` realizes
`Metric.infDist x C`. -/
private lemma dist_eq_infDist_of_forall_le {Y : Type u} [MetricSpace Y] {C : Set Y} {x p : Y}
    (hp : p ∈ C) (hmin : ∀ q ∈ C, dist x p ≤ dist x q) :
    dist x p = Metric.infDist x C := by
  exact le_antisymm ((Metric.le_infDist ⟨p, hp⟩).2 fun {_} hq => hmin _ hq)
    (Metric.infDist_le_dist_of_mem hp)

/-- Clamping a real number to `[-1, 1]` gives a nearest point in that interval. -/
private lemma abs_sub_projIcc_le_abs_sub_of_mem_Icc (x t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |x - ((clampToSegment x : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ |x - t| := by
  by_cases hxleft : x ≤ -1
  · rw [clampToSegment, Set.projIcc_of_le_left neg_one_le_one hxleft]
    change |x - (-1 : ℝ)| ≤ |x - t|
    rw [abs_of_nonpos (sub_nonpos.mpr hxleft),
      abs_of_nonpos (sub_nonpos.mpr (hxleft.trans ht.1))]
    exact neg_le_neg (sub_le_sub_left ht.1 x)
  · by_cases hxright : 1 ≤ x
    · rw [clampToSegment, Set.projIcc_of_right_le neg_one_le_one hxright]
      change |x - (1 : ℝ)| ≤ |x - t|
      rw [abs_of_nonneg (sub_nonneg.mpr hxright),
        abs_of_nonneg (sub_nonneg.mpr (ht.2.trans hxright))]
      exact sub_le_sub_left ht.2 x
    · have hxmem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_not_ge hxleft, le_of_not_ge hxright⟩
      rw [clampToSegment, Set.projIcc_of_mem neg_one_le_one hxmem]
      change |x - x| ≤ |x - t|
      rw [sub_self, abs_zero]
      exact abs_nonneg _

/-- In the lifted real plane with the sup metric, clamping the first coordinate to `[-1, 1]`
and setting the second coordinate to zero gives a best approximation from the horizontal segment. -/
private lemma horizontal_segment_projection_is_best (x : ULift.{u} (ℝ × ℝ)) :
    IsBestApproximation x horizontalSegment
      (ULift.up (((clampToSegment x.down.1 : Set.Icc (-1 : ℝ) 1) : ℝ), 0)) := by
  have hp : ULift.up (((clampToSegment x.down.1 : Set.Icc (-1 : ℝ) 1) : ℝ), 0) ∈
      horizontalSegment := ⟨rfl, (clampToSegment x.down.1).2⟩
  refine ⟨hp, dist_eq_infDist_of_forall_le hp ?_⟩
  intro q hq
  change q.down.2 = 0 ∧ q.down.1 ∈ Set.Icc (-1 : ℝ) 1 at hq
  simp only [ULift.dist_eq, Prod.dist_eq, hq.1, Real.dist_eq]
  exact max_le_max (abs_sub_projIcc_le_abs_sub_of_mem_Icc x.down.1 q.down.1 hq.2) le_rfl

/-- In the lifted real plane with the sup metric, every point of the horizontal segment
`[-1, 1] × {0}` has distance at least `1` from `(0, 1)`. -/
private lemma one_le_dist_top_point_of_mem_horizontal_segment (q : ULift.{u} (ℝ × ℝ))
    (hq : q ∈ horizontalSegment) :
    1 ≤ dist (ULift.up ((0 : ℝ), 1)) q := by
  change q.down.2 = 0 ∧ q.down.1 ∈ Set.Icc (-1 : ℝ) 1 at hq
  rw [ULift.dist_eq, ULift.down_up, Prod.dist_eq]
  apply le_max_of_le_right
  rw [hq.1, Real.dist_eq]
  norm_num

/-- There is a subset of a real normed space that is proximinal but not Chebyshev.
In the lifted sup-norm plane, clamping the first coordinate gives a best approximation on the
segment `[-1, 1] × {0}` for every point. Every point of the segment is at distance `1` from
`(0, 1)`, so best approximations need not be unique. -/
public theorem exists_proximinal_not_chebyshev :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (C : Set X),
      IsProximinalIn C ∧ ¬ IsChebyshev C := by
  refine ⟨ULift.{u} (ℝ × ℝ), inferInstance, inferInstance, horizontalSegment, ?_, ?_⟩
  · intro x
    exact ⟨_, horizontal_segment_projection_is_best x⟩
  · intro hcheb
    let x0 : ULift.{u} (ℝ × ℝ) := ULift.up ((0 : ℝ), 1)
    let p0 : ULift.{u} (ℝ × ℝ) := ULift.up ((0 : ℝ), 0)
    let p1 : ULift.{u} (ℝ × ℝ) := ULift.up ((1 : ℝ), 0)
    have hp0_mem : p0 ∈ horizontalSegment := by
      change (0 : ℝ) = 0 ∧ (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
      norm_num [Set.mem_Icc]
    have hp1_mem : p1 ∈ horizontalSegment := by
      change (0 : ℝ) = 0 ∧ (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
      norm_num [Set.mem_Icc]
    have hp0_dist : dist x0 p0 = 1 := by
      norm_num [x0, p0, ULift.dist_up_up, Prod.dist_eq, Real.dist_eq, max_def]
    have hp1_dist : dist x0 p1 = 1 := by
      norm_num [x0, p1, ULift.dist_up_up, Prod.dist_eq, Real.dist_eq, max_def]
    have hp0_best : IsBestApproximation x0 horizontalSegment p0 := by
      refine ⟨hp0_mem, dist_eq_infDist_of_forall_le hp0_mem ?_⟩
      intro q hq
      rw [hp0_dist]
      exact one_le_dist_top_point_of_mem_horizontal_segment q hq
    have hp1_best : IsBestApproximation x0 horizontalSegment p1 := by
      refine ⟨hp1_mem, dist_eq_infDist_of_forall_le hp1_mem ?_⟩
      intro q hq
      rw [hp1_dist]
      exact one_le_dist_top_point_of_mem_horizontal_segment q hq
    have hp0_eq_hp1 : p0 = p1 := (hcheb x0).unique hp0_best hp1_best
    have h : (0 : ℝ) = 1 := congrArg (fun p : ULift.{u} (ℝ × ℝ) => p.down.1) hp0_eq_hp1
    exact zero_ne_one h

end Metric
