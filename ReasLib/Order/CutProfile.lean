/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Finset.Max

/-! Optional real intervals and comparison profiles for finite cut arrangements. -/

public section

namespace Set

/-- An open real interval whose left or
right endpoint may be absent, in which case that side is unbounded. -/
@[expose] def realGap (lower upper : Option ℝ) : Set ℝ :=
  {x | lower.elim True (· < x) ∧ upper.elim True (x < ·)}

/-- Membership in a real gap means satisfying both strict bounds whose endpoints are present. -/
theorem mem_realGap {lower upper : Option ℝ} {x : ℝ} :
    x ∈ realGap lower upper ↔ lower.elim True (· < x) ∧ upper.elim True (x < ·) :=
  Iff.rfl

end Set

namespace Polynomial

open Set (realGap)

/-- Two points have matching cut profiles when both strict comparisons with
each cut agree with the corresponding comparisons on the other side. -/
@[expose] def sameCutProfile {ι : Type*} (left right : ι → ℝ) (x y : ℝ) : Prop :=
  ∀ i, (left i < x ↔ right i < y) ∧ (x < left i ↔ y < right i)

/-- Cut profiles can be compared in either direction. -/
lemma sameCutProfile.symm {ι : Type*} {left right : ι → ℝ} {x y : ℝ}
    (h : sameCutProfile left right x y) : sameCutProfile right left y x :=
  -- Reverse each comparison without changing its cut index.
  fun i ↦ ⟨(h i).1.symm, (h i).2.symm⟩

/-- A point at a cut must correspond to the
paired cut. -/
lemma sameCutProfile.eq_cut {ι : Type*} {left right : ι → ℝ} {x y : ℝ}
    (h : sameCutProfile left right x y) {i : ι} (hx : x = left i) : y = right i := by
  -- Neither of the two strict comparisons is possible at a cut.
  subst x
  exact le_antisymm (le_of_not_gt fun hy ↦ lt_irrefl _ ((h i).1.mpr hy))
    (le_of_not_gt fun hy ↦ lt_irrefl _ ((h i).2.mpr hy))

/-- Every point has a counterpart for two
finite arrangements with matching orders of their cuts. -/
lemma exists_sameCutProfile_right {ι : Type*} [Fintype ι] {left right : ι → ℝ}
    (horder : ∀ i j, left i < left j ↔ right i < right j) (x : ℝ) :
    ∃ y, sameCutProfile left right x y := by
  classical
  by_cases hcut : ∃ i, x = left i
  · -- A cut is paired with its image.
    obtain ⟨i, rfl⟩ := hcut
    exact ⟨right i, fun j ↦ ⟨horder j i, horder i j⟩⟩
  · -- Otherwise choose a point between the two finite sets of transported cuts.
    let lo := (Finset.univ.filter fun i ↦ left i < x).image right
    let hi := (Finset.univ.filter fun i ↦ x < left i).image right
    have hlo : ∀ t ∈ lo, ∃ i, left i < x ∧ right i = t := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    have hhi : ∀ t ∈ hi, ∃ i, x < left i ∧ right i = t := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    have hsep : ∀ t ∈ lo, ∀ s ∈ hi, t < s := by
      intro t ht s hs
      obtain ⟨i, hx, rfl⟩ := hlo t ht
      obtain ⟨j, hx', rfl⟩ := hhi s hs
      exact (horder i j).mp (hx.trans hx')
    obtain ⟨y, hly, hyu⟩ := Order.exists_between_finsets lo hi hsep
    refine ⟨y, fun i ↦ ?_⟩
    have hne : x ≠ left i := fun he ↦ hcut ⟨i, he⟩
    rcases hne.lt_or_gt with hx | hx
    · have hy := hyu _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
      exact ⟨iff_of_false hx.not_gt hy.not_gt, iff_of_true hx hy⟩
    · have hy := hly _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
      exact ⟨iff_of_true hx hy, iff_of_false hx.not_gt hy.not_gt⟩

/-- The strict upper-bound test for the
image of a finite family is detected at a greatest index, if there is one. -/
private lemma exists_optionalMax {ι α : Type*} [LinearOrder α] (s : Finset ι) (f : ι → α) :
    ∃ k : Option ι, (∀ i, k = some i → i ∈ s) ∧
      ∀ i ∈ s, k.elim False (fun j ↦ f i ≤ f j) := by
  -- Take a maximizer if the family is nonempty and no endpoint otherwise.
  by_cases h : s.Nonempty
  · obtain ⟨j, hj, hmax⟩ := s.exists_max_image f h
    exact ⟨some j, fun i hi ↦ Option.some.inj hi ▸ hj, hmax⟩
  · refine ⟨none, ?_, fun i hi ↦ h ⟨i, hi⟩⟩
    intro i hi
    cases hi

/-- An open cell off the cuts is exactly
the interval between optional maximal lower and minimal upper cuts. -/
private lemma sameCutProfile_iff_mem_realGap {ι : Type*} {cuts : ι → ℝ} {x : ℝ}
    (hnot : ∀ i, x ≠ cuts i) {lo hi : Option ι}
    (hl : ∀ i, lo = some i → cuts i < x) (hu : ∀ i, hi = some i → x < cuts i)
    (hlmax : ∀ i, cuts i < x → lo.elim False (fun j ↦ cuts i ≤ cuts j))
    (humin : ∀ i, x < cuts i → hi.elim False (fun j ↦ cuts j ≤ cuts i)) (z : ℝ) :
    sameCutProfile cuts cuts x z ↔ z ∈ realGap (lo.map cuts) (hi.map cuts) := by
  constructor
  · intro h
    -- The profile agrees in particular at the extremal cuts.
    have hL : (lo.map cuts).elim True (· < z) := by
      cases lo with
      | none => trivial
      | some i => exact (h i).1.mp (hl i rfl)
    have hU : (hi.map cuts).elim True (z < ·) := by
      cases hi with
      | none => trivial
      | some i => exact (h i).2.mp (hu i rfl)
    exact ⟨hL, hU⟩
  · intro hz i
    -- Every other cut is farther out than the endpoint on its side.
    rcases (hnot i).lt_or_gt with hx | hx
    · have hz' : z < cuts i := by
        cases hi with
        | none => exact (humin i hx).elim
        | some j => exact hz.2.trans_le (humin i hx)
      exact ⟨iff_of_false hx.not_gt hz'.not_gt, iff_of_true hx hz'⟩
    · have hz' : cuts i < z := by
        cases lo with
        | none => exact (hlmax i hx).elim
        | some j => exact (hlmax i hx).trans_lt hz.1
      exact ⟨iff_of_true hx hz', iff_of_false hx.not_gt hz'.not_gt⟩

/-- Matching points off two ordered finite
cut arrangements have cells described by the same optional endpoint indices. -/
lemma exists_sameCutProfile_gaps {ι : Type*} [Fintype ι] {left right : ι → ℝ} {x y : ℝ}
    (horder : ∀ i j, left i < left j ↔ right i < right j)
    (hxy : sameCutProfile left right x y) (hnot : ∀ i, x ≠ left i) :
    ∃ lo hi : Option ι,
      (∀ z, sameCutProfile left left x z ↔ z ∈ realGap (lo.map left) (hi.map left)) ∧
      (∀ z, sameCutProfile right right y z ↔ z ∈ realGap (lo.map right) (hi.map right)) := by
  -- The extremal indices are chosen on the left, then preserved by the cut order.
  classical
  let L := Finset.univ.filter fun i ↦ left i < x
  let U := Finset.univ.filter fun i ↦ x < left i
  obtain ⟨lo, hl, hlo⟩ := exists_optionalMax L left
  obtain ⟨hi, hu, hhi⟩ := exists_optionalMax U (fun i ↦ OrderDual.toDual (left i))
  have hL (i : ι) : i ∈ L ↔ left i < x := by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
  have hU (i : ι) : i ∈ U ↔ x < left i := by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨lo, hi, sameCutProfile_iff_mem_realGap hnot
    (fun i hi ↦ (hL i).mp (hl i hi)) (fun i hi' ↦ (hU i).mp (hu i hi'))
    (fun i hx ↦ hlo i ((hL i).mpr hx)) (fun i hx ↦ hhi i ((hU i).mpr hx)), ?_⟩
  have hnotR (i : ι) : y ≠ right i := fun hy ↦ hnot i (hxy.symm.eq_cut hy)
  have hle (i j : ι) : left i ≤ left j ↔ right i ≤ right j := by
    simpa only [not_lt] using not_congr (horder j i)
  refine sameCutProfile_iff_mem_realGap hnotR
    (fun i hi' ↦ (hxy i).1.mp ((hL i).mp (hl i hi')))
    (fun i hi' ↦ (hxy i).2.mp ((hU i).mp (hu i hi'))) ?_ ?_
  · intro i hy
    have h := hlo i ((hL i).mpr ((hxy i).1.mpr hy))
    rcases lo with _ | j
    · exact h
    · exact (hle i j).mp h
  · intro i hy
    have h := hhi i ((hU i).mpr ((hxy i).2.mpr hy))
    rcases hi with _ | j
    · exact h
    · exact (hle j i).mp h

/-- Cut profile agreement is transitive. -/
lemma sameCutProfile.trans {ι : Type*} {left mid right : ι → ℝ} {x y z : ℝ}
    (hxy : sameCutProfile left mid x y) (hyz : sameCutProfile mid right y z) :
    sameCutProfile left right x z :=
  -- Compose each strict comparison at its common index.
  fun i ↦ ⟨(hxy i).1.trans (hyz i).1, (hxy i).2.trans (hyz i).2⟩

/-- Corresponding points in distinct
cut-profile cells retain their strict order. -/
lemma sameCutProfile.lt_iff_of_distinctCells {ι : Type*} {left right : ι → ℝ} {x y x' y' : ℝ}
    (hxy : sameCutProfile left right x y) (hxy' : sameCutProfile left right x' y')
    (hsep : ¬ sameCutProfile left left x x') : x < x' ↔ y < y' := by
  -- A reversal would force both comparisons with each cut to be unchanged.
  have sameOfReverse {l r : ι → ℝ} {a b c d : ℝ}
      (hab : sameCutProfile l r a b) (hcd : sameCutProfile l r c d) (hac : a < c) (hdb : d ≤ b) :
      sameCutProfile l l a c := by
    intro i
    exact ⟨⟨fun ha ↦ ha.trans hac, fun hc ↦ (hab i).1.mpr (((hcd i).1.mp hc).trans_le hdb)⟩,
      ⟨fun ha ↦ (hcd i).2.mpr (hdb.trans_lt ((hab i).2.mp ha)), fun hc ↦ hac.trans hc⟩⟩
  constructor
  · exact fun hlt ↦ lt_of_not_ge fun hge ↦ hsep (sameOfReverse hxy hxy' hlt hge)
  · intro hlt
    refine lt_of_not_ge fun hge ↦ hsep ?_
    exact hxy.trans ((sameOfReverse hxy.symm hxy'.symm hlt hge).trans hxy'.symm)

end Polynomial
