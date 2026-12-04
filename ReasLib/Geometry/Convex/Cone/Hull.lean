/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finsupp.Order

/-!
# Cone hulls and nonnegative combinations

Membership in the pointed cone hull of a finite family is equivalent to a
nonnegative linear combination of its generators. Equivalently, the hull is the
image of the nonnegative orthant under the linear combination map. Over the reals
it is also the convex hull of the sums with natural-number coefficients.

Adjoining the origin to the generators of a convex cone hull gives the pointed
cone hull. For a convex set, its pointed cone hull consists of the origin and the
positive multiples of its points. The convex cone hull commutes with linear
equivalences and is unchanged by taking the convex hull of the generators first.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open scoped BigOperators

namespace PointedCone

section Real

variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A point belongs to the pointed cone hull of a finite image if and only if it is
a nonnegative linear combination of the generators indexed by that finset. -/
theorem mem_hull_finset_image_iff {s : Finset ι} {x : ι → E} {y : E} :
    y ∈ (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) ↔
      ∃ a : ι → NNReal, ∑ i ∈ s, (a i : ℝ) • x i = y := by
  change y ∈ Submodule.span {r : ℝ // 0 ≤ r} (x '' (s : Set ι)) ↔ _
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i ↦ ⟨(a i : ℝ), (a i).property⟩, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun i ↦ ⟨(a i : ℝ), (a i).property⟩, ha⟩

/-- Viewed as a convex cone, the real pointed cone hull of a set is the convex cone
hull of that set with the origin adjoined. -/
theorem toConvexCone_hull_eq_hull_union_zero (S : Set E) :
    (PointedCone.hull ℝ S : ConvexCone ℝ E) = ConvexCone.hull ℝ (S ∪ {0}) := by
  have hzero : (0 : E) ∈ ConvexCone.hull ℝ (S ∪ {0}) :=
    ConvexCone.subset_hull (Or.inr rfl)
  apply le_antisymm
  · have hle : PointedCone.hull ℝ S ≤
        (ConvexCone.hull ℝ (S ∪ {0})).toPointedCone hzero :=
      Submodule.span_le.mpr fun _ hy ↦ ConvexCone.subset_hull (Or.inl hy)
    exact fun _ hy ↦ hle hy
  · exact ConvexCone.hull_min fun y hy ↦ by
      rcases hy with hy | rfl
      · exact PointedCone.subset_hull hy
      · exact (PointedCone.hull ℝ S).zero_mem

end Real

section OrderedSemiring

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E]

/-- Membership in the pointed cone hull of a finite image is equivalent to a sum
with nonnegative coefficients indexed by the finset subtype. -/
theorem mem_hull_finset_image_iff_exists_nonneg_subtype_sum
    {s : Finset ι} {x : ι → E} {y : E} :
    y ∈ (PointedCone.hull 𝕜 (x '' (s : Set ι)) : Set E) ↔
      ∃ a : s → 𝕜, (∀ i, 0 ≤ a i) ∧ (∑ i : s, a i • x i.1) = y := by
  change y ∈ Submodule.span {r : 𝕜 // 0 ≤ r} (x '' (s : Set ι)) ↔ _
  rw [Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i ↦ (a i : 𝕜), fun i ↦ (a i).property, ha⟩
  · rintro ⟨a, hnonneg, ha⟩
    exact ⟨fun i ↦ ⟨a i, hnonneg i⟩, ha⟩

end OrderedSemiring

section Real

variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The pointed cone hull of a finite image is the image of the nonnegative
coefficient orthant under the linear map sending coefficients to the sum
of the scaled generators. -/
theorem linearCombination_image_nonneg_eq_hull_finset_image (s : Finset ι) (x : ι → E) :
    Fintype.linearCombination ℝ (fun i : s ↦ x i.1) '' {a : s → ℝ | ∀ i, 0 ≤ a i} =
      (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) := by
  ext y
  rw [mem_hull_finset_image_iff_exists_nonneg_subtype_sum]
  simp only [Set.mem_image, Set.mem_ofPred_eq, Fintype.linearCombination_apply]

/-- A point belongs to the pointed cone hull of a finite family exactly when it is a
sum of the generators with nonnegative real coefficients. -/
theorem mem_hull_range_iff_exists_nonneg_sum [Fintype ι] {rays : ι → E} {y : E} :
    y ∈ (PointedCone.hull ℝ (Set.range rays) : Set E) ↔
      ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ y = ∑ i, a i • rays i := by
  change y ∈ Submodule.span NNReal (Set.range rays) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i ↦ (a i : ℝ), fun i ↦ (a i).property, ha.symm⟩
  · rintro ⟨a, hnonneg, ha⟩
    exact ⟨fun i ↦ ⟨a i, hnonneg i⟩, ha.symm⟩

end Real

section OrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- A point in the pointed cone hull of a finset is a nonnegative linear combination
of the vectors in that finset, with coefficients indexed by its element subtype. -/
theorem exists_nonneg_sum_of_mem_hull_finset [DecidableEq E] {t : Finset E} {x : E}
    (hx : x ∈ PointedCone.hull 𝕜 (↑t : Set E)) :
    ∃ coeff : t → 𝕜, (∀ i, 0 ≤ coeff i) ∧ x = ∑ i : t, coeff i • (i : E) := by
  have hx' : x ∈ PointedCone.hull 𝕜 (id '' (t : Set E)) := by
    simpa only [Set.image_id] using hx
  obtain ⟨coeff, hcoeff, hsum⟩ :=
    mem_hull_finset_image_iff_exists_nonneg_subtype_sum.mp hx'
  exact ⟨coeff, hcoeff, hsum.symm⟩

/-- A nonnegative linear combination indexed by the element subtype of a finset
belongs to the pointed cone hull of that finset. -/
theorem mem_hull_finset_of_nonneg_sum [DecidableEq E] {t : Finset E} {x : E}
    (coeff : t → 𝕜) (hcoeff : ∀ i, 0 ≤ coeff i) (hx : x = ∑ i : t, coeff i • (i : E)) :
    x ∈ PointedCone.hull 𝕜 (↑t : Set E) := by
  change x ∈ (PointedCone.hull 𝕜 (↑t : Set E) : Set E)
  simpa only [Set.image_id] using
    (mem_hull_finset_image_iff_exists_nonneg_subtype_sum (s := t) (x := id)).mpr
      ⟨coeff, hcoeff, hx.symm⟩

end OrderedField

open scoped Pointwise in
/-- A point in the pointed hull of a convex set is either `0` or a
positive multiple of a point of the set. -/
theorem mem_hull_of_convex_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Q₁ : Set V} (hQ₁_convex : Convex ℝ Q₁) {z : V} :
    z ∈ (hull ℝ Q₁ : Set V) ↔
      z = 0 ∨ ∃ r : ℝ, 0 < r ∧ z ∈ r • Q₁ := by
  constructor
  · intro hz
    -- Expand pointed-hull membership into a finite conical combination.
    have hz' := (PointedCone.mem_hull_set (R := ℝ) (s := Q₁) (x := z)).1 hz
    rcases hz' with ⟨c, hcQ₁, hnonneg, rfl⟩
    let r : ℝ := c.sum fun x a => a
    by_cases hr : r = 0
    · left
      -- If the total coefficient sum vanishes, every nonnegative coefficient vanishes.
      have hzero : ∀ x ∈ c.support, c x = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => hnonneg x)).1 (by
          simpa [r, Finsupp.sum] using hr)
      change ∑ x ∈ c.support, c x • x = 0
      apply Finset.sum_eq_zero
      intro x hx
      simp [hzero x hx]
    · right
      -- Otherwise, normalize by the positive total weight and use convexity.
      have hrpos : 0 < r := by
        exact lt_of_le_of_ne (Finsupp.sum_nonneg' (fun x => hnonneg x)) (Ne.symm hr)
      refine ⟨r, hrpos, ?_⟩
      refine Set.mem_smul_set.mpr ?_
      refine ⟨c.support.centerMass (fun x => c x) id, ?_, ?_⟩
      · apply hQ₁_convex.centerMass_mem
        · intro x hx
          exact hnonneg x
        · simpa [r, Finsupp.sum] using hrpos
        · intro x hx
          exact hcQ₁ hx
      · have hr' : (∑ x ∈ c.support, c x) ≠ 0 := by
          simpa [r, Finsupp.sum] using hr
        simp [r, Finsupp.sum, Finset.centerMass, hr', smul_smul]
  · intro hz
    rcases hz with rfl | ⟨r, hr, hz⟩
    · exact (hull ℝ Q₁).zero_mem
    · rcases Set.mem_smul_set.mp hz with ⟨x, hxQ₁, rfl⟩
      exact (hull ℝ Q₁).smul_mem hr.le (PointedCone.subset_hull hxQ₁)

end PointedCone
