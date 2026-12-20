/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function

/-!
# Jensen defects with values in a prescribed set

For a map between modules, `Function.IsConvexWithRespectTo` requires the difference
between the value at a strict convex combination and the corresponding combination
of values to lie in a given set. In an ordered codomain, taking this set to be the
nonnegative elements gives precisely concavity on the whole domain.
-/

public section

universe u v w

namespace Function

/-- A map `R : H → E` is convex with respect to `K` if, for every `x, y : H` and
every `α ∈ ]0, 1[`, the strict Jensen defect
`R (α • x + (1 - α) • y) - α • R x - (1 - α) • R y` belongs to `K`. -/
@[expose] def IsConvexWithRespectTo {H : Type u} {E : Type v}
    [AddCommMonoid H] [AddCommGroup E] (𝕜 : Type w) [Ring 𝕜] [Preorder 𝕜]
    [Module 𝕜 H] [Module 𝕜 E] (R : H → E) (K : Set E) : Prop :=
  ∀ x y {α : 𝕜}, α ∈ Set.Ioo (0 : 𝕜) 1 →
    R (α • x + (1 - α) • y) - α • R x - (1 - α) • R y ∈ K

/-- If `R` is convex with respect to `K`, its Jensen defect at any two points and
any coefficient in the open unit interval belongs to `K`. -/
theorem IsConvexWithRespectTo.defect_mem
    {𝕜 : Type w} {H : Type u} {E : Type v}
    [Ring 𝕜] [Preorder 𝕜] [AddCommMonoid H] [Module 𝕜 H] [AddCommGroup E] [Module 𝕜 E]
    {R : H → E} {K : Set E} (hR : R.IsConvexWithRespectTo 𝕜 K)
    {x y : H} {α : 𝕜} (hα : α ∈ Set.Ioo (0 : 𝕜) 1) :
    R (α • x + (1 - α) • y) - α • R x - (1 - α) • R y ∈ K :=
  hR x y hα

/-- Over a linearly ordered ring, a map into an ordered additive commutative group
is concave on the whole domain if and only if its strict Jensen defects are
nonnegative, that is, if it is convex with respect to `Set.Ici 0`. -/
theorem isConvexWithRespectTo_nonneg_iff_concaveOn_univ
    {𝕜 : Type w} {H : Type u} {E : Type v}
    [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid H] [Module 𝕜 H]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E]
    {R : H → E} :
    R.IsConvexWithRespectTo 𝕜 (Set.Ici (0 : E)) ↔ ConcaveOn 𝕜 Set.univ R := by
  rw [concaveOn_iff_forall_pos]
  constructor
  · intro hR
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hb_eq : b = 1 - a := by
      rw [eq_sub_iff_add_eq, add_comm b a]
      exact hab
    have ha_mem : a ∈ Set.Ioo (0 : 𝕜) 1 := by
      refine ⟨ha, ?_⟩
      rw [← hab]
      exact lt_add_of_pos_right a hb
    have hdef := hR.defect_mem (x := x) (y := y) ha_mem
    rw [hb_eq]
    exact sub_nonneg.mp (by simpa only [Set.mem_Ici, sub_sub] using hdef)
  · intro hR x y α hα
    change 0 ≤ R (α • x + (1 - α) • y) - α • R x - (1 - α) • R y
    rw [sub_sub]
    exact sub_nonneg.mpr <|
      hR.2 (Set.mem_univ x) (Set.mem_univ y) hα.1 (sub_pos.mpr hα.2) (add_sub_cancel _ _)

end Function
