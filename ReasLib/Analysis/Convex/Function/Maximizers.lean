/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.Face
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Maximizers of convex functions

A real-valued convex function that attains its maximum at a point of the
intrinsic interior is constant on its entire constraint set. In general,
the maximizers form an extreme subset. If an open segment between feasible
points contains a maximizer, both endpoints are maximizers.

A function convex on the convex hull of a set has the same supremum in
`WithTop ℝ` on the hull as on the generating set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 32.
-/

@[expose] public section

/-- The points of a set at which a function attains its maximum over that set. -/
def maximizersOn {E β : Type*} [Preorder β] (f : E → β) (C : Set E) : Set E :=
  {x | x ∈ C ∧ IsMaxOn f C x}

/-- A convex function attaining a maximum in the intrinsic interior of its constraint set
is constant there. -/
theorem ConvexOn.eqOn_const_of_isMaxOn_of_mem_intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {z : E}
    (hf : ConvexOn ℝ C f) (hz : z ∈ intrinsicInterior ℝ C) (hmax : IsMaxOn f C z) :
    Set.EqOn f (fun _ ↦ f z) C := by
  intro x hx
  obtain ⟨t, ht, hy⟩ := exists_lineMap_mem_of_mem_intrinsicInterior hz hx
  have htpos : 0 < t := zero_lt_one.trans ht
  have hinv : t⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ ht⟩
  have hseg : z ∈ openSegment ℝ x (AffineMap.lineMap x z t) := by
    simpa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ htpos.ne'] using
      lineMap_mem_openSegment ℝ x (AffineMap.lineMap x z t) hinv
  exact (hmax hx).antisymm (hf.le_left_of_right_le hx hy hseg (hmax hy))

/-- The maximizers of a convex function form an extreme subset of its constraint set. -/
theorem ConvexOn.isFace_maximizersOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ C f) : IsFace (𝕜 := ℝ) C (maximizersOn f C) := by
  refine ⟨hf.1, fun _ hx ↦ hx.1, ?_⟩
  intro x hx y hy z hz hseg
  have hxz : f x = f z := (hz.2 hx).antisymm (hf.le_left_of_right_le hx hy hseg (hz.2 hy))
  exact ⟨hx, fun w hw ↦ hxz ▸ hz.2 hw⟩

/-- A real convex function has the same supremum in `WithTop ℝ` on a generating set
and on its convex hull. -/
theorem ConvexOn.sSup_image_convexHull
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ (convexHull ℝ S) f) :
    sSup ((fun x ↦ (f x : WithTop ℝ)) '' convexHull ℝ S) =
      sSup ((fun x ↦ (f x : WithTop ℝ)) '' S) := by
  -- Local instance justification (proof-local temporary data): Jensen's maximum principle
  -- uses additive inverses induced by the real scalar action, while the statement uses the given monoid.
  letI := Module.addCommMonoidToAddCommGroup ℝ (M := E)
  refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hf.exists_ge_of_mem_convexHull (subset_convexHull ℝ S) hx
    exact ⟨(f y : WithTop ℝ), ⟨y, hy, rfl⟩, WithTop.coe_le_coe.mpr hxy⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(f x : WithTop ℝ), ⟨x, subset_convexHull ℝ S hx, rfl⟩, le_rfl⟩
