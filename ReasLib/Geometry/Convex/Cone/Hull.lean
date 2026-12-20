/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finsupp.Order
import ReasLib.Geometry.Convex.Conic

public import Mathlib.Analysis.Convex.Hull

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

/-- A point in the pointed cone hull of a finite family is precisely a sum of the
generators weighted by nonnegative scalars indexed by that family. -/
theorem mem_hull_range_iff_exists_nonneg_smul_sum [Fintype ι] {rays : ι → E} {y : E} :
    y ∈ (PointedCone.hull 𝕜 (Set.range rays) : Set E) ↔
      ∃ a : ι → 𝕜, (∀ i, 0 ≤ a i) ∧ y = ∑ i, a i • rays i := by
  change y ∈ Submodule.span {r : 𝕜 // 0 ≤ r} (Set.range rays) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i ↦ (a i : 𝕜), fun i ↦ (a i).property, ha.symm⟩
  · rintro ⟨a, hnonneg, ha⟩
    exact ⟨fun i ↦ ⟨a i, hnonneg i⟩, ha.symm⟩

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

/-- The convex hull of the natural-coefficient sums of a finite family of vectors
in a real module is the pointed cone hull of that family. -/
theorem convexHull_natCombination_eq_hull_range {q : ℕ} (v : Fin q → E) :
    convexHull ℝ {x : E | ∃ a : Fin q → ℕ, x = ∑ j, (a j : ℝ) • v j} =
      (PointedCone.hull ℝ (Set.range v) : Set E) := by
  let S : Set E := {x | ∃ a : Fin q → ℕ, x = ∑ j, (a j : ℝ) • v j}
  change convexHull ℝ S = _
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (PointedCone.hull ℝ (Set.range v)).convex
    rintro x ⟨a, ha⟩
    exact mem_hull_range_iff_exists_nonneg_smul_sum.mpr
      ⟨fun j ↦ (a j : ℝ), fun j ↦ Nat.cast_nonneg (a j), ha⟩
  · intro x hx
    obtain ⟨μ, hμ, hx_eq⟩ := mem_hull_range_iff_exists_nonneg_smul_sum.mp hx
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ j, μ j)
    have hN_pos : 0 < (N : ℝ) :=
      lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ hμ j) hN
    let w : Fin (q + 1) → ℝ :=
      Fin.cons (1 - (∑ j, μ j) / (N : ℝ)) (fun j ↦ μ j / (N : ℝ))
    let z : Fin (q + 1) → E := Fin.cons 0 (fun j ↦ (N : ℝ) • v j)
    have hw_nonneg (i : Fin (q + 1)) : 0 ≤ w i := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [w, Fin.cons_zero] using sub_nonneg.mpr ((div_le_one hN_pos).mpr hN.le)
      · simpa only [w, Fin.cons_succ] using div_nonneg (hμ j) hN_pos.le
    have hw_sum : ∑ i, w i = 1 := by
      simp only [Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.sum_div, sub_add_cancel]
    have hz (i : Fin (q + 1)) : z i ∈ S := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨fun _ ↦ 0, by simp [z]⟩
      · refine ⟨fun l ↦ if l = j then N else 0, ?_⟩
        rw [Finset.sum_eq_single j]
        · simp [z]
        · intro l _ hlj
          simp [hlj]
        · simp
    have hmem : (∑ i, w i • z i) ∈ convexHull ℝ S := by
      apply (@Convex.sum_mem (R := ℝ) (E := E) (ι := Fin (q + 1))
        _ (Module.addCommMonoidToAddCommGroup ℝ) _) (t := Finset.univ) (w := w) (z := z)
      · exact convex_convexHull ℝ S
      · exact fun i _ ↦ hw_nonneg i
      · exact hw_sum
      · exact fun i _ ↦ subset_convexHull ℝ S (hz i)
    rw [hx_eq]
    simpa only [Fin.sum_univ_succ (f := fun i ↦ w i • z i), w, z, Fin.cons_zero,
      Fin.cons_succ, smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hN_pos.ne'] using hmem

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

/-- Every point of the convex cone hull of a set is a finite nonnegative
linear combination of points of that set. -/
theorem ConvexCone.exists_fin_sum_of_mem_hull {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {z : E} (hz : z ∈ ConvexCone.hull ℝ S) :
    ∃ m : ℕ, ∃ v : Fin m → E, ∃ lam : Fin m → ℝ,
      (∀ i, v i ∈ S) ∧ (∀ i, 0 ≤ lam i) ∧ z = ∑ i, lam i • v i := by
  have hz' : z ∈ Conic.cone ℝ S :=
    (ConvexCone.hull_min (C := (PointedCone.hull ℝ S : ConvexCone ℝ E))
      (fun _ hx ↦ PointedCone.subset_hull hx)) hz
  obtain ⟨m, v, hv, hcomb⟩ := Conic.mem_cone_iff.mp hz'
  obtain ⟨lam, hlam, hsum⟩ := Conic.isConicCombination_iff.mp hcomb
  exact ⟨m, v, lam, hv, hlam, hsum⟩

/-- Linear equivalences commute with `ConvexCone.hull` on the level of sets. -/
lemma convexCone_hull_image_linearEquiv {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (D : Set E) :
    e '' (ConvexCone.hull ℝ D : Set E) = (ConvexCone.hull ℝ (e '' D) : Set F) := by
  classical
  apply Set.Subset.antisymm
  ·
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hsubset :
        D ⊆
          (ConvexCone.comap e.toLinearMap (ConvexCone.hull ℝ (e '' D)) : Set E) := by
      intro d hd
      have hd' :
          e d ∈ (ConvexCone.hull ℝ (e '' D) : Set F) := by
        exact (ConvexCone.subset_hull (R := ℝ) (s := e '' D)) ⟨d, hd, rfl⟩
      simpa using hd'
    have hx' :
        x ∈
          (ConvexCone.comap e.toLinearMap (ConvexCone.hull ℝ (e '' D)) : Set E) :=
      (ConvexCone.hull_min (s := D)
          (C := ConvexCone.comap e.toLinearMap (ConvexCone.hull ℝ (e '' D))) hsubset) hx
    have hx'' :
        e x ∈ (ConvexCone.hull ℝ (e '' D) : Set F) := by
      simpa using
        (ConvexCone.mem_comap (f := e.toLinearMap) (C := ConvexCone.hull ℝ (e '' D))
            (x := x)).1 hx'
    exact hx''
  ·
    intro y hy
    have hy' :
        e.symm y ∈ (ConvexCone.hull ℝ D : Set E) := by
      have hsubset :
          (e '' D) ⊆
            (ConvexCone.comap e.symm.toLinearMap (ConvexCone.hull ℝ D) : Set F) := by
        intro d hd
        rcases hd with ⟨x, hx, rfl⟩
        have hx' : x ∈ (ConvexCone.hull ℝ D : Set E) :=
          (ConvexCone.subset_hull (R := ℝ) (s := D)) hx
        simpa using hx'
      have hy'' :
          y ∈
            (ConvexCone.comap e.symm.toLinearMap (ConvexCone.hull ℝ D) : Set F) :=
        (ConvexCone.hull_min (s := e '' D)
            (C := ConvexCone.comap e.symm.toLinearMap (ConvexCone.hull ℝ D)) hsubset) hy
      simpa using
        (ConvexCone.mem_comap (f := e.symm.toLinearMap) (C := ConvexCone.hull ℝ D)
            (x := y)).1 hy''
    exact ⟨e.symm y, hy', by simp⟩

/-- Taking the cone hull after `convexHull` does not change the cone. -/
lemma ConvexCone.hull_convexHull {E : Type*}
    [AddCommGroup E] [Module ℝ E] (D : Set E) :
    (ConvexCone.hull ℝ (convexHull ℝ D) : Set E) = (ConvexCone.hull ℝ D : Set E) := by
  classical
  apply Set.Subset.antisymm
  ·
    have hsubset : convexHull ℝ D ⊆ (ConvexCone.hull ℝ D : Set E) := by
      refine convexHull_min (ConvexCone.subset_hull (R := ℝ) (s := D)) ?_
      exact (ConvexCone.hull ℝ D).convex
    intro x hx
    exact
      (ConvexCone.hull_min (s := convexHull ℝ D) (C := ConvexCone.hull ℝ D) hsubset) hx
  ·
    have hsubset :
        D ⊆ (ConvexCone.hull ℝ (convexHull ℝ D) : Set E) := by
      intro x hx
      have hx' : x ∈ convexHull ℝ D :=
        (subset_convexHull (𝕜 := ℝ) (s := D)) hx
      exact (ConvexCone.subset_hull (R := ℝ) (s := convexHull ℝ D)) hx'
    intro x hx
    exact
      (ConvexCone.hull_min (s := D)
          (C := ConvexCone.hull ℝ (convexHull ℝ D)) hsubset) hx
