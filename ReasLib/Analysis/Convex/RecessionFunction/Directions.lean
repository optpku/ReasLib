/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Constancy and lineality of recession profiles

The constancy space of an extended-real recession profile consists of
directions where both signed values are nonpositive. Its lineality space
consists of directions where negating the direction negates the value.
When the zero sublevel of the profile is a set's recession cone, the
constancy space is the intersection of that cone with its negative.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open scoped Pointwise

namespace Function

/-- The constancy space of `g` consists of directions where both `g y` and `g (-y)` are
nonpositive. For a recession function these are the directions of constancy. -/
@[expose] def constancySpace {E : Type*} [Neg E] (g : E → EReal) : Set E :=
  {y | g y ≤ 0 ∧ g (-y) ≤ 0}

/-- A direction belongs to the constancy space precisely when both signed values are
nonpositive. -/
theorem mem_constancySpace_iff {E : Type*} [Neg E] {g : E → EReal} {y : E} :
    y ∈ constancySpace g ↔ g y ≤ 0 ∧ g (-y) ≤ 0 :=
  Iff.rfl

/-- The lineality space of `g` consists of directions where the two signed values are
opposites. In particular, this defines the lineality space of a recession function. -/
@[expose] def linealitySpace {E : Type*} [Neg E] (g : E → EReal) : Set E :=
  {y | g (-y) = -g y}

/-- A direction belongs to the lineality space precisely when the value at its negative
is the negative of its value. -/
theorem mem_linealitySpace_iff {E : Type*} [Neg E] {g : E → EReal} {y : E} :
    y ∈ linealitySpace g ↔ g (-y) = -g y :=
  Iff.rfl

/-- If a ray recession cone consists of the directions where `f0_plus` is nonpositive,
its intersection with its negative is the constancy space of `f0_plus`. -/
theorem neg_rayRecessionCone_inter_eq_constancySpace
    {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {f0_plus : E → EReal}
    (hEq : Set.rayRecessionCone ℝ S = {y | f0_plus y ≤ 0}) :
    (-Set.rayRecessionCone ℝ S) ∩ Set.rayRecessionCone ℝ S = constancySpace f0_plus := by
  rw [hEq]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_ofPred_eq, mem_constancySpace_iff, and_comm]

end Function
