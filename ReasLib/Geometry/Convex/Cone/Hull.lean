module

public import Mathlib.Data.NNReal.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

open scoped BigOperators

namespace PointedCone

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

/-- Membership in the pointed cone hull of a finite image is equivalent to a sum
with nonnegative real coefficients indexed by the finset subtype. -/
theorem mem_hull_finset_image_iff_exists_nonneg_subtype_sum
    {s : Finset ι} {x : ι → E} {y : E} :
    y ∈ (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) ↔
      ∃ a : s → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i : s, a i • x i.1) = y := by
  change y ∈ Submodule.span {r : ℝ // 0 ≤ r} (x '' (s : Set ι)) ↔ _
  rw [Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i ↦ (a i : ℝ), fun i ↦ (a i).property, ha⟩
  · rintro ⟨a, hnonneg, ha⟩
    exact ⟨fun i ↦ ⟨a i, hnonneg i⟩, ha⟩

/-- The pointed cone hull of a finite image is the image of the nonnegative
coefficient orthant under the linear map sending coefficients to the sum
of the scaled generators. -/
theorem linearCombination_image_nonneg_eq_hull_finset_image (s : Finset ι) (x : ι → E) :
    Fintype.linearCombination ℝ (fun i : s ↦ x i.1) '' {a : s → ℝ | ∀ i, 0 ≤ a i} =
      (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) := by
  ext y
  rw [mem_hull_finset_image_iff_exists_nonneg_subtype_sum]
  simp only [Set.mem_image, Set.mem_setOf_eq, Fintype.linearCombination_apply]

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

end PointedCone
