/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Halfspace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A nonconvex union of planar wedges

Each wedge is the intersection of two closed half-spaces in the Euclidean
plane and is convex. Their union contains `(0, 1)` and `(-2, -2)` but
omits their midpoint `(-1, -1/2)`, so the union is nonconvex.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

open scoped RealInnerProductSpace

namespace ReasLib.Analysis.Convex.NonconvexUnion

private def firstCoordNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Pi.single 0 (1 : ℝ))

private def diagonalNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private def diagonalDifferenceNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

/-- The closed wedge in the Euclidean plane defined by `x 0 + x 1 ≤ 1` and `0 ≤ x 0`. -/
public noncomputable def rightWedge : Set (EuclideanSpace ℝ (Fin 2)) :=
  halfSpace diagonalNormal 1 ∩ InnerProductSpace.upperHalfSpace firstCoordNormal 0

/-- The closed wedge in the Euclidean plane defined by `0 ≤ x 0 - x 1` and `x 0 ≤ 0`. -/
public noncomputable def leftWedge : Set (EuclideanSpace ℝ (Fin 2)) :=
  InnerProductSpace.upperHalfSpace diagonalDifferenceNormal 0 ∩ halfSpace firstCoordNormal 0

/-- A point lies in the right wedge exactly when its coordinate sum is at most one
and its first coordinate is nonnegative. -/
@[simp] public theorem mem_rightWedge_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightWedge ↔ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 := by
  simp [rightWedge, diagonalNormal, firstCoordNormal, mem_halfSpace_iff,
    InnerProductSpace.mem_upperHalfSpace_iff, PiLp.inner_apply, Fin.sum_univ_two]

/-- A point lies in the left wedge exactly when its first coordinate is at least its
second coordinate and is nonpositive. -/
@[simp] public theorem mem_leftWedge_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ leftWedge ↔ 0 ≤ x 0 - x 1 ∧ x 0 ≤ 0 := by
  simp [leftWedge, diagonalDifferenceNormal, firstCoordNormal, mem_halfSpace_iff,
    InnerProductSpace.mem_upperHalfSpace_iff, PiLp.inner_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- The union of the right and left closed wedges in the Euclidean plane. -/
@[expose] public def wedgeUnion : Set (EuclideanSpace ℝ (Fin 2)) :=
  rightWedge ∪ leftWedge

/-- The right wedge is convex over the reals. -/
public theorem convex_rightWedge : Convex ℝ rightWedge := by
  unfold rightWedge InnerProductSpace.upperHalfSpace
  exact (convex_halfSpace_owner _ _).inter (convex_halfSpace_owner _ _)

/-- The left wedge is convex over the reals. -/
public theorem convex_leftWedge : Convex ℝ leftWedge := by
  unfold leftWedge InnerProductSpace.upperHalfSpace
  exact (convex_halfSpace_owner _ _).inter (convex_halfSpace_owner _ _)

/-- The union of the two convex wedges is nonconvex: it omits the midpoint of
`(0, 1)` and `(-2, -2)`, although it contains both points. -/
public theorem not_convex_wedgeUnion : ¬ Convex ℝ wedgeUnion := by
  intro hD
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]
  have hx : x ∈ rightWedge := by
    rw [mem_rightWedge_iff]
    norm_num [x, PiLp.toLp_apply]
  have hy : y ∈ leftWedge := by
    rw [mem_leftWedge_iff]
    norm_num [y, PiLp.toLp_apply]
  have hxUnion : x ∈ wedgeUnion := (Set.mem_union x rightWedge leftWedge).mpr (Or.inl hx)
  have hyUnion : y ∈ wedgeUnion := (Set.mem_union y rightWedge leftWedge).mpr (Or.inr hy)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ wedgeUnion :=
    hD hxUnion hyUnion (by norm_num) (by norm_num) (by norm_num)
  have hxy :
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![-1, -(1 / 2 : ℝ)] := by
    ext i
    fin_cases i <;>
      norm_num [x, y, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  have hnot : WithLp.toLp 2 ![-1, -(1 / 2 : ℝ)] ∉ wedgeUnion := by
    intro h
    rcases (Set.mem_union _ rightWedge leftWedge).mp h with h | h
    · rw [mem_rightWedge_iff] at h
      norm_num [PiLp.toLp_apply] at h
    · rw [mem_leftWedge_iff] at h
      norm_num [PiLp.toLp_apply] at h
  exact hnot (hxy ▸ hmid)

end ReasLib.Analysis.Convex.NonconvexUnion
