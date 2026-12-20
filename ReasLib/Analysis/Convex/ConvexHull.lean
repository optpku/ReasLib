/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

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

open scoped Pointwise BigOperators in
/-- Weighted Minkowski sums lie in the convex hull of the union. -/
lemma weighted_sum_subset_convexHull {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (C : ι → Set E) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    (∑ i, lam i • C i) ⊆ convexHull Real (⋃ i, C i) := by
  classical
  intro x hx
  rcases
      (Set.mem_finsetSum (t := (Finset.univ : Finset (ι)))
        (f := fun i => lam i • C i) (a := x)).1 hx with
    ⟨y, hy, hsumy⟩
  have hy' : ∀ i, ∃ z, z ∈ C i ∧ y i = lam i • z := by
    intro i
    have hyi : y i ∈ lam i • C i := by
      simpa using (hy (i := i) (by simp))
    rcases Set.mem_smul_set.1 hyi with ⟨z, hzC, hzy⟩
    exact ⟨z, hzC, hzy.symm⟩
  choose z hzC hzy using hy'
  have hzU : ∀ i, z i ∈ ⋃ i, C i := by
    intro i
    exact Set.mem_iUnion.2 ⟨i, hzC i⟩
  have hxsum : ∑ i, lam i • z i = x := by
    calc
      ∑ i, lam i • z i = ∑ i, y i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hzy i).symm
      _ = x := hsumy
  have hconv : Convex Real (convexHull Real (⋃ i, C i)) := by
    simpa using (convex_convexHull (𝕜 := Real) (s := ⋃ i, C i))
  have hzHull : ∀ i, z i ∈ convexHull Real (⋃ i, C i) := by
    intro i
    exact
      (subset_convexHull (𝕜 := Real) (s := ⋃ i, C i)) (Set.mem_iUnion.2 ⟨i, hzC i⟩)
  have hlam' : ∀ i ∈ (Finset.univ : Finset (ι)), 0 ≤ lam i := by
    intro i hi
    exact hlam i
  have hsum' : ∑ i ∈ (Finset.univ : Finset (ι)), lam i = 1 := by
    simpa using hsum
  have hzHull' :
      ∀ i ∈ (Finset.univ : Finset (ι)), z i ∈ convexHull Real (⋃ i, C i) := by
    intro i hi
    exact hzHull i
  have hxmem :
      (∑ i, lam i • z i) ∈ convexHull Real (⋃ i, C i) :=
    Convex.sum_mem (s := convexHull Real (⋃ i, C i)) (t := (Finset.univ : Finset (ι)))
      (w := lam) (z := z) hconv hlam' hsum' hzHull'
  simpa [hxsum] using hxmem
