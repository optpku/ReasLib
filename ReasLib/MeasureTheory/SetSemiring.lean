/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Logic.Encodable.Lattice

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
  have h_disjoint : Pairwise (fun a b ↦ Disjoint (parts a) (parts b)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    by_cases hij : i = j
    · subst j
      exact (P i).disjoint a.2 b.2 fun heq ↦ hab (congrArg (Sigma.mk i) (Subtype.ext heq))
    · exact (disjoint_disjointed s hij).mono ((P i).le a.2) ((P j).le b.2)
  have h_union : (⋃ a, parts a) = ⋃ n, disjointed s n := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨a, ha⟩
      exact mem_iUnion.mpr ⟨a.1, (P a.1).le a.2.2 ha⟩
    · intro hx
      rcases mem_iUnion.mp hx with ⟨n, hn⟩
      have hx_sup : x ∈ (P n).parts.sup id := by
        rw [(P n).sup_parts]
        exact hn
      have hx_parts : x ∈ ⋃ t ∈ (P n).parts, t := by
        simpa [Finset.sup_set_eq_biUnion] using hx_sup
      rcases mem_iUnion.mp hx_parts with ⟨t, ht⟩
      rcases mem_iUnion.mp ht with ⟨htP, hxt⟩
      exact mem_iUnion.mpr ⟨⟨n, ⟨t, htP⟩⟩, hxt⟩
  obtain ⟨encoding⟩ := nonempty_encodable (Σ n, (P n).parts)
  let d : ℕ → Set α := fun n ↦ ⋃ a ∈ @Encodable.decode₂ (Σ n, (P n).parts) encoding n, parts a
  refine ⟨d, ?_, ?_, ?_⟩
  · intro n
    exact @Encodable.iUnion_decode₂_cases _ _ encoding parts (fun t ↦ t ∈ A) hA.empty_mem h_mem n
  · exact @Encodable.iUnion_decode₂_disjoint_on _ _ encoding parts h_disjoint
  · calc
      (⋃ n, d n) = ⋃ a, parts a := @Encodable.iUnion_decode₂ _ _ encoding parts
      _ = ⋃ n, disjointed s n := h_union
      _ = ⋃ n, s n := iUnion_disjointed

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

end MeasureTheory.IsSetSemiring
