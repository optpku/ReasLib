/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.Clutter
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Finite

/-!
# Blockers of finite set families

A transversal is a subset of the ground set that meets every member of a family.
The blocker consists of the inclusion-minimal transversals and is itself a clutter
on the same ground set. Every transversal contains a member of the blocker.

For a clutter, taking the blocker twice recovers the original family.
-/

public section

namespace Clutter

universe u

variable {α : Type u}
variable [DecidableEq α]

/-- A transversal of `S` on the finite ground set `E` is a finite subset of `E` meeting every
member of `S`. -/
structure IsTransversal (E : Finset α) (S : Set (Finset α)) (t : Finset α) : Prop where
  /-- A transversal stays inside the ground set. -/
  subset_ground : t ⊆ E
  /-- A transversal meets every member of the family. -/
  hits : ∀ s ∈ S, (s ∩ t).Nonempty

/-- Build a transversal witness from its ground-set and incidence properties. -/
def IsTransversal.ofSubsetGroundAndHits
    {E : Finset α} {S : Set (Finset α)} {t : Finset α}
    (h_ground : t ⊆ E)
    (h_hits : ∀ s ∈ S, (s ∩ t).Nonempty) :
    IsTransversal E S t :=
  ⟨h_ground, h_hits⟩

/-- Unfolding specification for `IsTransversal`. -/
theorem isTransversal_iff
    {E : Finset α} {S : Set (Finset α)} {t : Finset α} :
    IsTransversal E S t ↔
      t ⊆ E ∧ ∀ s ∈ S, (s ∩ t).Nonempty := by
  constructor
  · intro h
    exact ⟨h.subset_ground, h.hits⟩
  · rintro ⟨h_ground, h_hits⟩
    exact IsTransversal.ofSubsetGroundAndHits h_ground h_hits

/-- The blocker of a finite set family is the family of its inclusion-minimal transversals. -/
def blocker (E : Finset α) (S : Set (Finset α)) : Set (Finset α) :=
  {t | Minimal (fun u ↦ IsTransversal E S u) t}

/-- Membership in the blocker means being an inclusion-minimal transversal. -/
theorem mem_blocker_iff
    {E : Finset α} {S : Set (Finset α)} {t : Finset α} :
    t ∈ blocker E S ↔ Minimal (fun u ↦ IsTransversal E S u) t := by
  rfl

/-- Minimal transversals of a finite set family form an inclusion antichain. -/
theorem blockerAntichain
    (E : Finset α) (S : Set (Finset α)) :
    IsAntichain (· ⊆ ·) (blocker E S) := by
  intro s hs t ht hne hst
  let hs_min : Minimal (fun u ↦ IsTransversal E S u) s := mem_blocker_iff.mp hs
  let ht_min : Minimal (fun u ↦ IsTransversal E S u) t := mem_blocker_iff.mp ht
  have hts : t ⊆ s := ht_min.le_of_le hs_min.prop hst
  exact hne (Finset.Subset.antisymm hst hts)

/-- The blocker of a finite set family is a clutter on the same finite ground set. -/
theorem blocker_isClutterOn
    (E : Finset α) (S : Set (Finset α)) :
    IsClutterOn E (blocker E S) := by
  refine IsClutterOn.ofSubsetGroundAndAntichain ?_ (blockerAntichain E S)
  intro t ht
  exact (mem_blocker_iff.mp ht).prop.subset_ground

/-- Every member of a clutter is a transversal of its blocker. -/
lemma isTransversal_blocker_of_mem
    (E : Finset α) (S : Set (Finset α)) (hS : IsClutterOn E S)
    {s : Finset α} (hs : s ∈ S) :
    IsTransversal E (blocker E S) s := by
  refine IsTransversal.ofSubsetGroundAndHits (hS.subset_ground s hs) ?_
  intro t ht
  simpa [Finset.inter_comm] using (mem_blocker_iff.mp ht).prop.hits s hs

/-- Every transversal contains a blocker member. -/
lemma exists_blocker_subset_of_transversal
    (E : Finset α) (S : Set (Finset α)) {t : Finset α}
    (ht : IsTransversal E S t) :
    ∃ u : Finset α, u ∈ blocker E S ∧ u ⊆ t := by
  classical
  let candidates : Set (Finset α) := {u | u ⊆ t ∧ IsTransversal E S u}
  have ht_mem : t ∈ candidates := ⟨fun _ hx ↦ hx, ht⟩
  have hCandidatesFinite : candidates.Finite := by
    refine t.powerset.finite_toSet.subset ?_
    intro u hu
    exact Finset.mem_powerset.mpr hu.1
  obtain ⟨u, _, hu_min⟩ := hCandidatesFinite.exists_le_minimal ht_mem
  have hu_trans : IsTransversal E S u := hu_min.prop.2
  have hu_subset_t : u ⊆ t := hu_min.prop.1
  refine ⟨u, mem_blocker_iff.mpr ?_, hu_subset_t⟩
  refine ⟨hu_trans, ?_⟩
  intro v hv hvu
  exact hu_min.2 ⟨fun x hx ↦ hu_subset_t (hvu hx), hv⟩ hvu

/-- Every member of the double blocker contains a member of the original clutter. -/
lemma exists_mem_subset_of_mem_blocker_blocker
    (E : Finset α) (S : Set (Finset α)) (hS : IsClutterOn E S)
    {q : Finset α} (hq : q ∈ blocker E (blocker E S)) :
    ∃ s : Finset α, s ∈ S ∧ s ⊆ q := by
  classical
  by_contra hNo
  have hNo' : ∀ s ∈ S, ¬ s ⊆ q := by
    intro s hs hsq
    exact hNo ⟨s, hs, hsq⟩
  have hCompl : IsTransversal E S (E \ q) := by
    refine IsTransversal.ofSubsetGroundAndHits Finset.sdiff_subset ?_
    intro s hs
    obtain ⟨x, hxS, hxQ⟩ := Finset.not_subset.mp (hNo' s hs)
    have hxE : x ∈ E := hS.subset_ground s hs hxS
    exact ⟨x, by
      rw [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨hxS, hxE, hxQ⟩⟩
  obtain ⟨t, ht, ht_subset⟩ := exists_blocker_subset_of_transversal E S hCompl
  have hhit : (t ∩ q).Nonempty := (mem_blocker_iff.mp hq).prop.hits t ht
  obtain ⟨x, hx⟩ := hhit
  have hxT : x ∈ t := Finset.mem_of_mem_inter_left hx
  have hxQ : x ∈ q := Finset.mem_of_mem_inter_right hx
  have hxNotQ : x ∉ q := (Finset.mem_sdiff.mp (ht_subset hxT)).2
  exact hxNotQ hxQ

/-- The blocker of the blocker of a clutter is the original clutter. -/
theorem blocker_blocker_eq
    (E : Finset α) (S : Set (Finset α)) (hS : IsClutterOn E S) :
    blocker E (blocker E S) = S := by
  have hDoubleSubset : blocker E (blocker E S) ⊆ S := by
    intro q hq
    obtain ⟨s, hs, hsq⟩ := exists_mem_subset_of_mem_blocker_blocker E S hS hq
    have hs_eq_q :
        s = q :=
      Minimal.eq_of_le
        (mem_blocker_iff.mp hq)
        (isTransversal_blocker_of_mem E S hS hs)
        hsq
    simpa [hs_eq_q] using hs
  have hSubsetDouble : S ⊆ blocker E (blocker E S) := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ :=
      exists_blocker_subset_of_transversal E (blocker E S)
        (isTransversal_blocker_of_mem E S hS hs)
    have hqS : q ∈ S := hDoubleSubset hq
    by_cases hEq : q = s
    · simpa [hEq] using hq
    exfalso
    exact hS.antichain hqS hs hEq hqs
  ext q
  constructor
  · intro hq
    exact hDoubleSubset hq
  · intro hq
    exact hSubsetDouble hq

end Clutter
