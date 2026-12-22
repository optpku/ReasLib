/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Join
import ReasLib.Analysis.Convex.ClosedConvexHull
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Analysis.Convex.Caratheodory
public import ReasLib.Analysis.Convex.StandardSimplex
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension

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

/-- The convex hull of the union of a finite family of closed bounded convex sets
in a finite-dimensional real normed space is closed and bounded. -/
theorem convexHull_iUnion_closed_and_bounded
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : ι → Set E) (hCclosed : ∀ i, IsClosed (C i))
    (hCbdd : ∀ i, Bornology.IsBounded (C i)) (hCconv : ∀ i, Convex ℝ (C i)) :
    IsClosed (convexHull ℝ (⋃ i, C i)) ∧ Bornology.IsBounded (convexHull ℝ (⋃ i, C i)) := by
  have hcompact := isCompact_convexHull_iUnion_of_finite C hCconv
    (fun i => Metric.isCompact_iff_isClosed_bounded.mpr ⟨hCclosed i, hCbdd i⟩)
  exact ⟨hcompact.isClosed, hcompact.isBounded⟩

open scoped BigOperators

namespace ReasLib.Analysis.Convex

/-- The set of convex combinations of exactly `m` entries from `T`, allowing zero weights
and repeated points. -/
@[expose] def convexCombinations {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Set E) (m : ℕ) : Set E :=
  {y | ∃ (x : Fin m → E) (w : Fin m → ℝ),
    (∀ i, x i ∈ T) ∧ w ∈ standardSimplex ℝ (Fin m) ∧ y = ∑ i, w i • x i}

/-- Membership in the fixed-length combination set is witnessed by points of `T`
and a weight vector in the standard simplex. -/
theorem mem_convexCombinations_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : Set E} {m : ℕ} {y : E} :
    y ∈ convexCombinations T m ↔
      ∃ (x : Fin m → E) (w : Fin m → ℝ),
        (∀ i, x i ∈ T) ∧ w ∈ standardSimplex ℝ (Fin m) ∧ y = ∑ i, w i • x i :=
  Iff.rfl

/-- Fixed-length convex combinations from a compact set form a compact set. -/
theorem isCompact_convexCombinations {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {T : Set E} (hT : IsCompact T) (m : ℕ) :
    IsCompact (convexCombinations T m) := by
  let f : (Fin m → ℝ) × (Fin m → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd)
  have himage : convexCombinations T m =
      f '' (standardSimplex ℝ (Fin m) ×ˢ Set.univ.pi (fun _ : Fin m => T)) := by
    ext y
    constructor
    · rintro ⟨x, w, hx, hw, rfl⟩
      exact ⟨(w, x), ⟨hw, fun i _ => hx i⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hw, hx⟩, rfl⟩
      exact ⟨x, w, fun i => hx i (Set.mem_univ i), hw, rfl⟩
  rw [himage]
  exact (IsCompact.prod (isCompact_standardSimplex ℝ (Fin m))
    (isCompact_univ_pi fun _ => hT)).image hf

/-- In a finite-dimensional real module, a convex hull is the union of the sets of
combinations of length at most one more than the ambient dimension. -/
theorem convexHull_eq_iUnion_convexCombinations {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (T : Set E) :
    convexHull ℝ T = ⋃ m : Fin (Module.finrank ℝ E + 2), convexCombinations T m := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, _, hyt, hcard⟩ :=
      exists_affineIndependent_convexCombination_of_mem_convexHull hy
    have hdim : Module.finrank ℝ (affineSpan ℝ T).direction ≤ Module.finrank ℝ E := by
      simpa using Submodule.finrank_mono
        (le_top : (affineSpan ℝ T).direction ≤ (⊤ : Submodule ℝ E))
    let e : Fin t.card ≃ t := (Finset.equivFinOfCardEq rfl).symm
    let x : Fin t.card → E := fun i => e i
    have hrange : Set.range x = (t : Set E) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hz
        exact ⟨e.symm ⟨z, hz⟩, by simp [x]⟩
    rw [← hrange] at hyt
    obtain ⟨w, hw, hsum, hy_eq⟩ :=
      mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hyt
    refine Set.mem_iUnion.mpr ⟨⟨t.card, Nat.lt_succ_of_le
      (hcard.trans (Nat.add_le_add_right hdim 1))⟩, x, w, fun i => ht (e i).property,
      ⟨hw, hsum⟩, ?_⟩
    exact hy_eq
  · intro hy
    obtain ⟨m, x, w, hx, ⟨hw, hsum⟩, hy_eq⟩ := Set.mem_iUnion.mp hy
    apply convexHull_mono (Set.range_subset_iff.mpr hx)
    exact mem_convexHull_range_iff_exists_barycentric_weights_fintype.mpr
      ⟨w, hw, hsum, hy_eq⟩

/-- The convex hull of a compact set in a finite-dimensional real normed space is compact. -/
theorem isCompact_convexHull_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  rw [convexHull_eq_iUnion_convexCombinations]
  exact isCompact_iUnion fun m => isCompact_convexCombinations hS m

section FiniteDimensionalNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : Set E}

/-- The convex hull of the closure of a bounded set is closed in a finite-dimensional
real normed space. -/
theorem isClosed_convexHull_closure_of_isBounded (hS : Bornology.IsBounded S) :
    IsClosed (convexHull ℝ (closure S)) :=
  (isCompact_convexHull_of_isCompact hS.isCompact_closure).isClosed

/-- For a bounded set in a finite-dimensional real normed space, every limit of points
in its convex hull lies in the convex hull of its closure. -/
private theorem closure_convexHull_subset_convexHull_closure_of_isBounded
    (hS : Bornology.IsBounded S) :
    closure (convexHull ℝ S) ⊆ convexHull ℝ (closure S) :=
  closure_minimal (convexHull_mono subset_closure) (isClosed_convexHull_closure_of_isBounded hS)

/-- Closure and convex hull commute on bounded sets in finite-dimensional real normed spaces. -/
theorem closure_convexHull_eq_convexHull_closure_of_isBounded (hS : Bornology.IsBounded S) :
    closure (convexHull ℝ S) = convexHull ℝ (closure S) :=
  Set.Subset.antisymm (closure_convexHull_subset_convexHull_closure_of_isBounded hS)
    (convexHull_closure_subset_closure_convexHull S)

/-- The convex hull of a closed bounded set in a finite-dimensional real normed space
is closed and bounded. -/
theorem isClosed_bounded_convexHull (hclosed : IsClosed S) (hbounded : Bornology.IsBounded S) :
    IsClosed (convexHull ℝ S) ∧ Bornology.IsBounded (convexHull ℝ S) := by
  have hcompact := isCompact_convexHull_of_isCompact (Metric.isCompact_of_isClosed_isBounded hclosed hbounded)
  exact ⟨hcompact.isClosed, hcompact.isBounded⟩

end FiniteDimensionalNormed

end ReasLib.Analysis.Convex
