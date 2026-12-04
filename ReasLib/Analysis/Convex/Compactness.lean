/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compactness of convex hulls

The convex join of two compact sets is compact by parametrizing the
segments between their points. Iterating this construction gives
compactness of the convex hull of a finite union of compact convex sets.

In a finite-dimensional real normed space, Carathéodory's theorem bounds
the length of the convex combinations needed to form a convex hull.
Compactness of those combinations then gives compactness of the convex
hull of any compact set. Consequently, closure and convex hull commute
on bounded sets, and the convex hull of a closed bounded set is closed
and bounded.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

/-- The convex join of two compact sets is compact because it is the
continuous image of the compact parameter space of endpoints together with a scalar in `[0,1]`. -/
theorem IsCompact.convexJoin {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  -- Parameterize each point of the join by its two endpoints and one interpolation scalar.
  have hjoin :
      _root_.convexJoin ℝ s t =
        (fun p : (E × E) × ℝ ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2) ''
          ((s ×ˢ t) ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      rcases mem_convexJoin.mp hz with ⟨x, hx, y, hy, hzSeg⟩
      rw [segment_eq_image] at hzSeg
      rcases hzSeg with ⟨a, ha, rfl⟩
      exact ⟨((x, y), a), ⟨⟨hx, hy⟩, ha⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases p with ⟨⟨x, y⟩, a⟩
      rcases hp with ⟨⟨hx, hy⟩, ha⟩
      refine mem_convexJoin.mpr ⟨x, hx, y, hy, ?_⟩
      rw [segment_eq_image]
      exact ⟨a, ha, rfl⟩
  -- Compactness follows from compactness of the parameter space and continuity of the join map.
  rw [hjoin]
  have hcont : Continuous fun p : (E × E) × ℝ ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2 := by
    fun_prop
  exact ((hs.prod ht).prod isCompact_Icc).image hcont

/-- The convex hull of a union of compact convex sets indexed by a finset is compact. -/
private lemma isCompact_convexHull_iUnion_finset {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (s : Finset ι) (C : ι → Set E)
    (hconv : ∀ i, Convex ℝ (C i)) (hcompact : ∀ i, IsCompact (C i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ s, C i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi ih =>
      have hUnion : (⋃ j ∈ insert i s, C j) = C i ∪ ⋃ j ∈ s, C j := by
        ext x
        simp
      rw [hUnion]
      by_cases hi_nonempty : (C i).Nonempty
      · by_cases hs_nonempty : (⋃ j ∈ s, C j).Nonempty
        · rw [convexHull_union hi_nonempty hs_nonempty, (hconv i).convexHull_eq]
          exact (hcompact i).convexJoin ih
        · have hs_empty : (⋃ j ∈ s, C j) = ∅ := Set.not_nonempty_iff_eq_empty.mp hs_nonempty
          simp [hs_empty, (hconv i).convexHull_eq, hcompact i]
      · have hi_empty : C i = ∅ := Set.not_nonempty_iff_eq_empty.mp hi_nonempty
        simp [hi_empty, ih]

-- For a nonempty family of nonempty members, convexity lets one regroup a convex
-- combination into one point per member. The hull is then the image of the
-- product of the members and the standard simplex under the barycentric map.
-- The induction also handles an empty family and empty members.
/-- The convex hull of a finite family of compact convex subsets of a real
topological vector space, hence in particular of a real Hilbert space, is compact. -/
theorem isCompact_convexHull_iUnion_of_finite
    {ι : Type*} [Finite ι] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (C : ι → Set E)
    (hconv : ∀ i, Convex ℝ (C i))
    (hcompact : ∀ i, IsCompact (C i)) :
    IsCompact (convexHull ℝ (⋃ i, C i) : Set E) := by
  classical
  simpa using isCompact_convexHull_iUnion_finset
    (@Finset.univ ι (Fintype.ofFinite ι)) C hconv hcompact
