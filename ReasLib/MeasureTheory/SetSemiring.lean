/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.SetSemiring
import ReasLib.Set.CountableUnion
public import ReasLib.Data.Set.Trace
import ReasLib.Set.Finpartition

/-!
# Semirings of sets

Finite and countable unions of members of a set semiring can be rewritten as
pairwise disjoint unions of members of the same semiring. The finite
decomposition gives a finite family, and the countable one partitions each
successive difference into finitely many pieces. Set semirings are also
preserved by preimages and by taking traces on subsets.
-/

public section

open Set

namespace MeasureTheory.IsSetSemiring

/-- A countable union of members of a set semiring can be written as a countable pairwise
disjoint union of members of the same semiring. -/
theorem exists_disjoint_iUnion_eq {α : Type*} {A : Set (Set α)}
    (hA : IsSetSemiring A) (s : ℕ → Set α) (hs : ∀ n, s n ∈ A) :
    ∃ d : ℕ → Set α, (∀ n, d n ∈ A) ∧
      Pairwise (fun i j ↦ Disjoint (d i) (d j)) ∧ (⋃ n, d n) = ⋃ n, s n := by
  classical
  have h_layers : ∀ n, disjointed s n ∈ supClosure A :=
    hA.isSetRing_supClosure.disjointed_mem (fun n ↦ subset_supClosure (hs n))
  choose P hP using fun n ↦ hA.mem_supClosure_iff.mp (h_layers n)
  let parts : (Σ n, (P n).parts) → Set α := fun a ↦ a.2.1
  have h_mem : ∀ a, parts a ∈ A := fun a ↦ hP a.1 a.2.2
  have h_disjoint : Pairwise (fun a b ↦ Disjoint (parts a) (parts b)) :=
    Finpartition.pairwiseDisjoint_sigma_parts (disjoint_disjointed s) P
  have h_union : (⋃ a, parts a) = ⋃ n, disjointed s n :=
    Finpartition.iUnion_sigma_parts P
  obtain ⟨encoding⟩ := nonempty_encodable (Σ n, (P n).parts)
  obtain ⟨d, hd_mem, hd_disjoint, hd_union⟩ :=
    Encodable.exists_nat_reindex_pairwiseDisjoint (encoding := encoding)
      hA.empty_mem parts h_mem h_disjoint
  exact ⟨d, hd_mem, hd_disjoint, hd_union.trans (h_union.trans iUnion_disjointed)⟩

/-- A finite union of members of a semiring of sets can be rewritten as a finite pairwise disjoint
union of members of the same semiring. The disjoint pieces form a single finset. -/
theorem exists_disjoint_biUnion_eq {Ω ι : Type*} {A : Set (Set Ω)}
    (hA : IsSetSemiring A) (t : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ t, s i ∈ A) :
    ∃ J : Finset (Set Ω), SetLike.coe J ⊆ A ∧ Set.PairwiseDisjoint (SetLike.coe J) id ∧
      ⋃₀ SetLike.coe J = ⋃ i ∈ t, s i := by
  classical
  let I : Finset (Set Ω) := t.image s
  have hI : (I : Set (Set Ω)) ⊆ A := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    exact hs i hi
  refine ⟨I.biUnion (hA.disjointOfUnion hI), ?_, ?_, ?_⟩
  · intro u hu
    change u ∈ I.biUnion (hA.disjointOfUnion hI) at hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
    exact hA.disjointOfUnion_subset hI hv huv
  · -- Mathlib already packages the flattened family as pairwise disjoint.
    rw [Finset.coe_biUnion]
    exact hA.pairwiseDisjoint_biUnion_disjointOfUnion hI
  · -- Rewrite the disjointized image family back to the original finite indexed union.
    calc
      ⋃₀ ((I.biUnion (hA.disjointOfUnion hI) : Finset (Set Ω)) : Set (Set Ω))
          = ⋃₀ ⋃ x ∈ I, (hA.disjointOfUnion hI x : Set (Set Ω)) := by
              simp [Finset.coe_biUnion]
      _ = ⋃₀ (I : Set (Set Ω)) := hA.sUnion_disjointOfUnion hI
      _ = ⋃ i ∈ t, s i := by
        change ⋃₀ (↑(t.image s) : Set (Set Ω)) = ⋃ i ∈ t, s i
        simp only [Finset.coe_image, Set.sUnion_image, Finset.mem_coe]

/-- Preimages of a semiring family along a map form a semiring. -/
theorem preimage {α β : Type*} {C : Set (Set β)} (hC : IsSetSemiring C)
    (f : α → β) :
    IsSetSemiring {s : Set α | ∃ t ∈ C, s = f ⁻¹' t} := by
  classical
  refine
    { empty_mem := ?_
      inter_mem := ?_
      sdiff_eq_sUnion' := ?_ }
  · -- Pull back the empty set.
    exact ⟨∅, hC.empty_mem, by simp⟩
  · -- Pull back intersections pointwise.
    rintro s ⟨u, hu, rfl⟩ t ⟨v, hv, rfl⟩
    exact ⟨u ∩ v, hC.inter_mem _ hu _ hv, by ext x; simp⟩
  · -- Pull back a finite disjoint decomposition of the difference upstairs.
    rintro s ⟨u, hu, rfl⟩ t ⟨v, hv, rfl⟩
    obtain ⟨I, hI, hdis, hdiff⟩ := hC.sdiff_eq_sUnion' u hu v hv
    refine ⟨I.image (fun w ↦ f ⁻¹' w), ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
      exact ⟨w', hI hw', rfl⟩
    · intro s hs t ht hst
      rcases Finset.mem_image.mp hs with ⟨s', hs', rfl⟩
      rcases Finset.mem_image.mp ht with ⟨t', ht', rfl⟩
      by_cases hEq : s' = t'
      · subst hEq
        exact (hst rfl).elim
      · exact (hdis hs' ht' hEq).preimage f
    · ext x
      constructor
      · intro hx
        have hx' : f x ∈ u \ v := by
          simpa [Set.mem_sdiff, Set.mem_preimage] using hx
        rw [hdiff] at hx'
        rcases mem_sUnion.mp hx' with ⟨i, hiI, hxi⟩
        exact mem_sUnion.mpr ⟨f ⁻¹' i, by exact Finset.mem_image.mpr ⟨i, hiI, rfl⟩, hxi⟩
      · intro hx
        rcases mem_sUnion.mp hx with ⟨j, hj, hxj⟩
        rcases Finset.mem_image.mp hj with ⟨i, hiI, rfl⟩
        have hx' : f x ∈ ⋃₀ ↑I := mem_sUnion.mpr ⟨i, hiI, hxj⟩
        have hxuv : f x ∈ u \ v := by rwa [← hdiff] at hx'
        simpa [Set.mem_sdiff, Set.mem_preimage] using hxuv

/-- Restricting a set semiring `C` to any subset `A` yields a set semiring on the subtype `A`. -/
theorem traceOn {Ω : Type*} (A : Set Ω) (C : Set (Set Ω))
    (hC : IsSetSemiring C) : IsSetSemiring (Set.traceOn C A) := by
  have hTrace : Set.traceOn C A = {s : Set A | ∃ t ∈ C, s = Subtype.val ⁻¹' t} :=
    Set.ext fun _ ↦ Set.mem_traceOn_iff
  rw [hTrace]
  exact hC.preimage (Subtype.val : A → Ω)

/-- The pullback to `A` of the difference of two members of a set semiring `C` is a finite
pairwise disjoint union of members of the trace of `C` on `A`. -/
private lemma traceOn_sdiff_eq_sUnion {Ω : Type*} (A : Set Ω) {C : Set (Set Ω)}
    (hC : IsSetSemiring C) {s t : Set Ω} (hs : s ∈ C) (ht : t ∈ C) :
    ∃ J : Finset (Set A), ↑J ⊆ Set.traceOn C A ∧ PairwiseDisjoint (J : Set (Set A)) id ∧
      Subtype.val ⁻¹' (s \ t) = ⋃₀ (↑J : Set (Set A)) := by
  rw [Set.preimage_sdiff]
  exact (traceOn A C hC).sdiff_eq_sUnion' _
    (Set.mem_traceOn_iff.mpr ⟨s, hs, rfl⟩) _
    (Set.mem_traceOn_iff.mpr ⟨t, ht, rfl⟩)

end MeasureTheory.IsSetSemiring
