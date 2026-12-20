/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Strict quasiconvexity

A function on a convex set is strictly quasiconvex when its value at an
interior point of a segment with distinct endpoints is strictly below the
larger endpoint value. This gives uniqueness of a minimizer whenever one
exists. On an ordered module, a strictly increasing or strictly decreasing
function on a convex set satisfies the strict quasiconvex inequality.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapters 10 and 11.
-/

public section
open Set

/-- Strict quasiconvexity on a convex domain: interior convex combinations lie below the larger endpoint value. -/
@[expose] def StrictQuasiconvexOn (𝕜 : Type*) {E F : Type*}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder F]
    (s:Set E) (f:E→F) : Prop :=
  Convex 𝕜 s ∧ ∀⦃x⦄,x∈s→∀⦃y⦄,y∈s→x≠y→∀⦃a b:𝕜⦄,
    0<a→0<b→a+b=1→f (a • x+b • y)<max (f x) (f y)

/-- A strictly quasiconvex function has at most one minimizer on its domain. -/
theorem StrictQuasiconvexOn.eq_of_isMinOn {𝕜 E F : Type*}
    [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DenselyOrdered 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder F]
    {s:Set E} {f:E→F} {x y:E} (hf:StrictQuasiconvexOn 𝕜 s f)
    (hxMin:IsMinOn f s x) (hyMin:IsMinOn f s y) (hx:x∈s) (hy:y∈s) : x=y := by
  by_contra hxy
  obtain ⟨a,ha,ha1⟩ := exists_between (zero_lt_one : (0:𝕜)<1)
  have hb : 0<1-a := sub_pos.mpr ha1
  have hab : a+(1-a)=1 := add_sub_cancel _ _
  have hz : a • x+(1-a) • y∈s := hf.1 hx hy ha.le hb.le hab
  have heq : f x=f y := le_antisymm (hxMin hy) (hyMin hx)
  have hstrict := hf.2 hx hy hxy ha hb hab
  rw [heq,max_self] at hstrict
  exact (not_lt_of_ge (hyMin hz)) hstrict

section

variable {𝕜 E F : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [LinearOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E]
  [IsStrictOrderedModule 𝕜 E] [LinearOrder F] {s : Set E} {f : E → F}

/-- A strictly increasing function on a convex subset of a linearly ordered module is strictly
quasiconvex there. Convexity keeps each interior combination in the set, and strict monotonicity
bounds its value strictly by the value at the larger endpoint. -/
theorem StrictMonoOn.strictQuasiconvexOn (hf : StrictMonoOn f s) (hs : Convex 𝕜 s) :
    StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := hs hx hy ha.le hb.le hab
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · have ha' : 1 - b = a := sub_eq_iff_eq_add.mpr hab.symm
    have hb' : b < 1 := hab ▸ lt_add_of_pos_left b ha
    have hz_lt : a • x + b • y < y := by
      simpa only [AffineMap.lineMap_apply_module, ha'] using
        (lineMap_lt_right_iff_lt_one hxy).2 hb'
    exact (hf hz hy hz_lt).trans_le (le_max_right _ _)
  · have hb' : 1 - a = b := sub_eq_iff_eq_add.mpr ((add_comm b a).trans hab).symm
    have ha' : a < 1 := hab ▸ lt_add_of_pos_right a hb
    have hz_lt : a • x + b • y < x := by
      simpa only [AffineMap.lineMap_apply_module, hb', add_comm (b • y) (a • x)] using
        (lineMap_lt_right_iff_lt_one hyx).2 ha'
    exact (hf hz hx hz_lt).trans_le (le_max_left _ _)

/-- A strictly decreasing function on a convex subset of a linearly ordered module is strictly
quasiconvex there. Convexity keeps each interior combination in the set, and strict antitonicity
bounds its value strictly by the value at the smaller endpoint. -/
theorem StrictAntiOn.strictQuasiconvexOn (hf : StrictAntiOn f s) (hs : Convex 𝕜 s) :
    StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := hs hx hy ha.le hb.le hab
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · have ha' : 1 - b = a := sub_eq_iff_eq_add.mpr hab.symm
    have hlt_z : x < a • x + b • y := by
      simpa only [AffineMap.lineMap_apply_module, ha'] using
        (left_lt_lineMap_iff_pos hxy).2 hb
    exact (hf hx hz hlt_z).trans_le (le_max_left _ _)
  · have hb' : 1 - a = b := sub_eq_iff_eq_add.mpr ((add_comm b a).trans hab).symm
    have hlt_z : y < a • x + b • y := by
      simpa only [AffineMap.lineMap_apply_module, hb', add_comm (b • y) (a • x)] using
        (left_lt_lineMap_iff_pos hyx).2 ha
    exact (hf hy hz hlt_z).trans_le (le_max_right _ _)

end
