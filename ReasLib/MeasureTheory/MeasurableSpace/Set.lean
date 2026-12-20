/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable operations on sets

A predicate on a subtype gives an ambient set supported on that subtype.
Reconstructing a set from its restrictions to a subset and to its complement
gives intersection and set difference, respectively.

With the coordinate sigma-algebra given by membership, intersection with and
removal of a fixed set are measurable. On a countable ambient space, passing
from a subtype predicate to its supported ambient set is also measurable.
-/

@[expose] public section

/-- A predicate on a subtype determines the corresponding ambient set supported on that subtype. -/
def Set.supportedSetOf {α : Type*} (S : Set α) (q : S → Prop) : Set α :=
  {a | ∃ ha : a ∈ S, q ⟨a, ha⟩}

/-- Restricting an ambient predicate to a subtype and rebuilding the ambient set simply
intersects with the support set. -/
lemma Set.supportedSetOf_restrict_eq_inter {α : Type*} (S : Set α) (q : α → Prop) :
    Set.supportedSetOf S (fun a : S ↦ q a) = {a | q a} ∩ S := by
  -- Proof comment: rebuilding from the subtype keeps exactly the coordinates in `S` that satisfy
  -- the original predicate.
  ext a
  constructor
  · rintro ⟨haS, ha⟩
    exact ⟨ha, haS⟩
  · rintro ⟨ha, haS⟩
    exact ⟨haS, ha⟩

/-- Rebuilding from the complementary block gives exactly the ambient configuration with the
supporting set deleted. -/
lemma Set.supportedSetOf_restrict_compl_eq_diff {α : Type*} (S : Set α) (q : α → Prop) :
    Set.supportedSetOf {a | a ∉ S} (fun a : {b // b ∉ S} ↦ q a) = {a | q a} \ S := by
  -- Proof comment: the complement-supported reconstruction keeps precisely the coordinates that
  -- survive deleting `S`.
  exact Set.supportedSetOf_restrict_eq_inter {a | a ∉ S} q

namespace MeasureTheory

/-- Removing a fixed subset is measurable in the coordinate measurable space on sets. -/
lemma measurable_set_sdiff_const {α : Type*} (F : Set α) :
    Measurable (fun s : Set α ↦ s \ F) := by
  refine measurable_set_iff.2 fun a ↦ ?_
  by_cases ha : a ∈ F
  · simpa only [Set.mem_sdiff, ha, not_true_eq_false, and_false] using
      (measurable_const : Measurable (fun _ : Set α ↦ False))
  · simpa only [Set.mem_sdiff, ha, not_false_eq_true, and_true] using measurable_set_mem a

/-- Intersecting with a fixed subset is measurable in the coordinate measurable space on sets. -/
lemma measurable_set_inter_const {α : Type*} (F : Set α) :
    Measurable (fun s : Set α ↦ s ∩ F) := by
  refine measurable_set_iff.2 fun a ↦ ?_
  by_cases ha : a ∈ F
  · simpa only [Set.mem_inter_iff, ha, and_true] using measurable_set_mem a
  · simpa only [Set.mem_inter_iff, ha, and_false] using
      (measurable_const : Measurable (fun _ : Set α ↦ False))

/-- The ambient set supported on a subtype varies measurably with the predicate on that subtype. -/
lemma measurable_supportedSetOf {α : Type*} [Countable α] (S : Set α) :
    Measurable (Set.supportedSetOf S) := by
  refine measurable_set_iff.2 fun a ↦ ?_
  by_cases ha : a ∈ S
  · simpa [Set.supportedSetOf, ha] using
      (measurable_pi_apply (⟨a, ha⟩ : S) :
        Measurable (fun q : S → Prop ↦ q ⟨a, ha⟩))
  · simp [Set.supportedSetOf, ha]

end MeasureTheory
