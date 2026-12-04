/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Suprema and convex combinations on convex hulls

A convex function has the same supremum on the hull of a finite nonempty
vertex set as on the vertices. For a quasiconvex function with values in a
complete lattice, the same holds for the hull of an arbitrary subset of
its domain, by convexity of sublevel sets.

A weighted Minkowski sum with nonnegative weights summing to one is
contained in the convex hull of the union of the summand sets.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

universe u v w

namespace ConvexOn

variable {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {E : Type v} [AddCommGroup E] [Module 𝕜 E]
variable {β : Type w} [ConditionallyCompleteLinearOrder β] [AddCommGroup β]
  [IsOrderedAddMonoid β] [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β]

/-- For a convex function on a set containing a finite nonempty vertex set, the supremum on the
convex hull of the vertices equals the supremum on the vertices themselves. -/
theorem sSup_image_convexHull_eq_sSup_image_vertices
    (t : Finset E) (ht : t.Nonempty) {C : Set E} {f : E → β} (hf : ConvexOn 𝕜 C f)
    (htC : (t : Set E) ⊆ C) :
    sSup (f '' convexHull 𝕜 (t : Set E)) = sSup (f '' (t : Set E)) := by
  have hpointwise_upper :
      ∀ y ∈ f '' convexHull 𝕜 (t : Set E), y ≤ t.sup' ht f := by
    rintro _ ⟨x, hx, rfl⟩
    exact hf.le_sup_of_mem_convexHull htC hx
  have hconv_nonempty : (f '' convexHull 𝕜 (t : Set E)).Nonempty :=
    ((Finset.Nonempty.to_set ht).mono (subset_convexHull 𝕜 (t : Set E))).image f
  have hbounded : BddAbove (f '' convexHull 𝕜 (t : Set E)) := ⟨_, hpointwise_upper⟩
  have hvertex_nonempty : (f '' (t : Set E)).Nonempty := (Finset.Nonempty.to_set ht).image f
  have himage_mono : f '' (t : Set E) ⊆ f '' convexHull 𝕜 (t : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_convexHull 𝕜 (t : Set E) hx, rfl⟩
  have hupper : sSup (f '' convexHull 𝕜 (t : Set E)) ≤ t.sup' ht f :=
    csSup_le hconv_nonempty hpointwise_upper
  have hlower : t.sup' ht f ≤ sSup (f '' convexHull 𝕜 (t : Set E)) := by
    rw [Finset.sup'_eq_csSup_image t ht f]
    exact csSup_le_csSup hbounded hvertex_nonempty himage_mono
  rw [Finset.sup'_eq_csSup_image t ht f] at hupper hlower
  exact le_antisymm hupper hlower

end ConvexOn

/-- For a quasiconvex function with values in a complete lattice, the supremum on the convex
hull of any subset of its domain equals the supremum on that subset. -/
theorem QuasiconvexOn.sSup_image_convexHull
    {𝕜 : Type u} [Semiring 𝕜] [PartialOrder 𝕜]
    {E : Type v} [AddCommMonoid E] [Module 𝕜 E]
    {β : Type w} [CompleteLattice β] {s C : Set E} {f : E → β}
    (hf : QuasiconvexOn 𝕜 s f) (hC : C ⊆ s) :
    sSup (f '' convexHull 𝕜 C) = sSup (f '' C) := by
  have hsubset : C ⊆ {x ∈ s | f x ≤ sSup (f '' C)} :=
    fun x hx ↦ ⟨hC hx, le_sSup (Set.mem_image_of_mem f hx)⟩
  refine le_antisymm (sSup_le ?_) (sSup_le_sSup (Set.image_mono (subset_convexHull 𝕜 C)))
  rintro _ ⟨x, hx, rfl⟩
  exact (convexHull_min hsubset (hf _) hx).2
