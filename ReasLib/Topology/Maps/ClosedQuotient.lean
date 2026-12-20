/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Maps/SubmersiveClosed.lean
-/

module

public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Maps.Basic
import ReasLib.Tactic.StacksAttribute

/-!
# Closed quotient maps

Mathlib provides `IsOpenQuotientMap`, but not the symmetric predicate for
surjective continuous closed maps. This module supplies that small Prop bundle,
its conversion to Mathlib's `Topology.IsQuotientMap`, and the subset-transport
API that is not already owned by Mathlib.
-/

@[expose] public section

open Set Topology

universe u v

section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} {T : Set Y}

/-- A closed quotient map is a surjective continuous closed map. It is equivalently a closed
map that is a quotient map. -/
@[stacks 0AAU "surjective continuous closed maps"]
structure IsClosedQuotientMap (f : X → Y) : Prop where
  /-- A closed quotient map is surjective. -/
  surjective : Function.Surjective f
  /-- A closed quotient map is continuous. -/
  continuous : Continuous f
  /-- A closed quotient map is closed. -/
  isClosedMap : IsClosedMap f

/-- **Stacks 0AAU** (part 1). A closed continuous map carries the closure of the preimage of
a subset of its range onto the closure of that subset. -/
@[stacks 0AAU "(1)"]
theorem IsClosedMap.image_closure_preimage_eq_closure
    (hf_closed : IsClosedMap f) (hf_cont : Continuous f) {T : Set Y}
    (hT : T ⊆ range f) :
    f '' closure (f ⁻¹' T) = closure T := by
  rw [← hf_closed.closure_image_eq_of_continuous hf_cont, image_preimage_eq_of_subset hT]

add_to_stacks 0AAU "(2)" IsCoinducing.isClosed_preimage

add_to_stacks 0AAU "(3)" IsCoinducing.isOpen_preimage

add_to_stacks 0AAU "submersive" IsClosedMap.isQuotientMap

namespace IsClosedQuotientMap

/-- Lemma 5.6.5 (5), tag 0AAU: a closed quotient map is a quotient map. -/
@[stacks 0AAU "surjective continuous closed maps are quotient maps"]
theorem isQuotientMap (hf : IsClosedQuotientMap f) : Topology.IsQuotientMap f :=
  hf.isClosedMap.isQuotientMap hf.continuous hf.surjective

/-- A closed quotient map is equivalently a closed map that is a quotient map. -/
theorem iff_isClosedMap_isQuotientMap :
    IsClosedQuotientMap f ↔ IsClosedMap f ∧ Topology.IsQuotientMap f := by
  constructor
  · intro hf
    exact ⟨hf.isClosedMap, hf.isQuotientMap⟩
  · rintro ⟨hclosed, hquotient⟩
    exact ⟨hquotient.surjective, hquotient.continuous, hclosed⟩

/-- Construct a closed quotient map from a closed map and a quotient map. -/
theorem of_isClosedMap_isQuotientMap (hclosed : IsClosedMap f) (hquotient : Topology.IsQuotientMap f) :
    IsClosedQuotientMap f :=
  iff_isClosedMap_isQuotientMap.mpr ⟨hclosed, hquotient⟩

/-- The identity is a closed quotient map. -/
protected theorem id : IsClosedQuotientMap (id : X → X) :=
  ⟨fun x => ⟨x, rfl⟩, continuous_id, IsClosedMap.id⟩

/-- Closed quotient maps are closed under composition. -/
theorem comp {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hg : IsClosedQuotientMap g) (hf : IsClosedQuotientMap f) :
    IsClosedQuotientMap (g ∘ f) :=
  ⟨hg.surjective.comp hf.surjective, hg.continuous.comp hf.continuous,
    hg.isClosedMap.comp hf.isClosedMap⟩

/-- Lemma 5.6.5 (4), tag 0AAU: a closed quotient map reflects locally closed subsets along
preimage. -/
@[stacks 0AAU "(4)"]
theorem isLocallyClosed_iff_preimage (hf : IsClosedQuotientMap f) :
    IsLocallyClosed T ↔ IsLocallyClosed (f ⁻¹' T) := by
  constructor
  · intro hT
    exact hT.preimage hf.continuous
  · intro hT
    rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff] at hT ⊢
    rw [← hf.isClosedMap.image_closure_preimage_eq_closure hf.continuous
      (show T ⊆ Set.range f from fun y _ ↦ hf.surjective y), ← image_sdiff_preimage]
    exact hf.isClosedMap _ hT

end IsClosedQuotientMap

end
