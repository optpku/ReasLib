/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.EMetricSpace.Weak
import Mathlib.Topology.MetricSpace.Basic

/-!
# Uniformity from the extended distance on the extended real line

The extended distance equips `EReal` with a pseudoemetric structure and hence a
uniformity for uniform convergence of extended-real-valued functions. For
`0 ≤ a ≤ b`, the distance equals `(b - a).toENNReal`. In particular, a nonnegative
real bound on the additive error from `a` to `b` also bounds their distance.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

namespace EReal

/-- The standard extended distance `edist` on `EReal` defines a pseudo emetric space
whose induced uniformity supports uniform convergence of `EReal`-valued functionals. -/
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace EReal :=
  let weak := instWeakEMetricSpaceEReal.toWeakPseudoEMetricSpace
  PseudoEMetricSpace.ofEDist weak.toEDist.edist weak.edist_self weak.edist_comm weak.edist_triangle

/-- For `0 ≤ a ≤ b` in `EReal`, the extended distance is the nonnegative difference
`(b - a).toENNReal`. -/
lemma edist_eq_toENNReal_sub_of_le
    {a b : EReal}
    (ha : 0 ≤ a)
    (hab : a ≤ b) :
    edist a b = (b - a).toENNReal := by
  revert ha hab
  refine EReal.induction₂
    (P := fun a b ↦ 0 ≤ a → a ≤ b → edist a b = (b - a).toENNReal)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · intro _ _
    simp
  · intro x hx _ hab
    simp at hab
  · intro _ hab
    simp at hab
  · intro x hx _ hab
    simp at hab
  · intro _ hab
    simp at hab
  · intro x hx _ _
    rfl
  · intro x hx _ hab
    simp at hab
  · intro _ _
    rfl
  · -- On finite reals, the weak `EReal` distance is the nonnegative real difference.
    intro x y hx hxy
    have hx' : 0 ≤ x := by
      exact_mod_cast hx
    have hxE : (0 : EReal) ≤ (x : EReal) := by
      exact_mod_cast hx'
    have hxy' : x ≤ y := by
      exact_mod_cast hxy
    rw [EReal.toENNReal_sub hxE]
    change edist (x : WithTop ℝ) (y : WithTop ℝ) = ENNReal.ofReal y - ENNReal.ofReal x
    change edist x y = ENNReal.ofReal y - ENNReal.ofReal x
    have hsub : x - y ≤ 0 := _root_.sub_nonpos.mpr hxy'
    rw [edist_dist, Real.dist_eq, abs_of_nonpos hsub, _root_.neg_sub]
    simpa using ENNReal.ofReal_sub y hx'
  · intro _ hab
    simp at hab
  · intro x hx ha _
    have ha' : 0 ≤ x := by
      exact_mod_cast ha
    exact (not_le_of_gt hx ha').elim
  · intro x hx ha _
    have ha' : 0 ≤ x := by
      exact_mod_cast ha
    exact (not_le_of_gt hx ha').elim
  · intro ha _
    simp at ha
  · intro x hx ha _
    simp at ha
  · intro ha _
    simp at ha
  · intro x hx ha _
    simp at ha
  · intro ha _
    simp at ha

/-- For `0 ≤ a ≤ b` in `EReal`, a nonnegative real additive error bound on `b`
above `a` also bounds their extended distance. -/
lemma edist_le_of_nonneg_le_add
    {a b : EReal}
    {c : ℝ}
    (ha : 0 ≤ a)
    (hab : a ≤ b)
    (hbc : b ≤ a + c)
    (_hc : 0 ≤ c) :
    edist a b ≤ ENNReal.ofReal c := by
  -- First rewrite the ordered nonnegative distance as a nonnegative `EReal` difference.
  calc
    edist a b = (b - a).toENNReal :=
      edist_eq_toENNReal_sub_of_le ha hab
    _ ≤ ((c : EReal)).toENNReal :=
      EReal.toENNReal_le_toENNReal (EReal.sub_le_of_le_add' hbc)
    _ = ENNReal.ofReal c := by
      simp

end EReal
