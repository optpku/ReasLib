/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

/-!
# Oriented convex sets

A convex set can be given supremum orientation, corresponding to its extended
indicator, or infimum orientation, corresponding to the negative indicator.
The oriented support bracket evaluates a dual functional over the set and
takes the extended-real supremum or infimum according to the orientation.
Reversing the orientation twice restores the original choice.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 39.
-/

@[expose] public section

/-- A choice of orientation for a convex set, corresponding to identifying it with either its
indicator function (supremum orientation) or the negative of its indicator function (infimum
orientation). -/
inductive ConvexSetOrientation : Type
  /-- Supremum orientation (identified with the convex indicator function). -/
  | supremum : ConvexSetOrientation
  /-- Infimum orientation (identified with the concave negative indicator function). -/
  | infimum : ConvexSetOrientation

/-- The opposite orientation: supremum becomes infimum, and infimum becomes supremum. -/
def ConvexSetOrientation.opposite : ConvexSetOrientation → ConvexSetOrientation
  | .supremum => .infimum
  | .infimum => .supremum

/-- A convex set in a real vector space, equipped with a choice of orientation. -/
structure OrientedConvexSet (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The underlying set. -/
  carrier : Set E
  /-- Convexity of the underlying set. -/
  isConvex : Convex ℝ carrier
  /-- The chosen orientation. -/
  orientation : ConvexSetOrientation

/-- Reversing a convex-set orientation twice restores the original orientation. -/
@[simp] theorem ConvexSetOrientation.opposite_opposite (o : ConvexSetOrientation) :
    o.opposite.opposite = o := by
  cases o <;> rfl

/-- The oriented support bracket takes the supremum of the dual evaluations over the
carrier in supremum orientation and their infimum in infimum orientation. -/
noncomputable def OrientedConvexSet.bracket {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : OrientedConvexSet E) (xStar : E →ₗ[ℝ] ℝ) : EReal :=
  match C.orientation with
  | .supremum => SupportFunction.support_function C.carrier xStar
  | .infimum => sInf ((fun x => (xStar x : EReal)) '' C.carrier)

/-- In supremum orientation the bracket is the supremum of the dual evaluations. -/
theorem OrientedConvexSet.bracket_of_supremum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : OrientedConvexSet E) (xStar : E →ₗ[ℝ] ℝ) (h : C.orientation = .supremum) :
    C.bracket xStar = sSup ((fun x => (xStar x : EReal)) '' C.carrier) := by
  simp [bracket, h, SupportFunction.support_function]

/-- In infimum orientation the bracket is the infimum of the dual evaluations. -/
theorem OrientedConvexSet.bracket_of_infimum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : OrientedConvexSet E) (xStar : E →ₗ[ℝ] ℝ) (h : C.orientation = .infimum) :
    C.bracket xStar = sInf ((fun x => (xStar x : EReal)) '' C.carrier) := by
  simp [bracket, h]
