/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Connected/Clopen.lean
-/

module

public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sets.Closeds

/-! # Connectedness and clopen sets

Connectedness corresponds to simplicity of the Boolean algebra of clopen sets.
The predicates on subsets express saturation by components and representation
as an intersection of clopens.
-/

@[expose] public section

universe u

open Set

variable {X : Type u} [TopologicalSpace X]

namespace Set

/-- A subset is an intersection of clopen subsets. -/
@[stacks 04PL "intersections of open and closed subsets"]
def IsIntersectionOfClopens (T : Set X) : Prop :=
  ∃ S : Set (Set X), (∀ Z ∈ S, IsClopen Z) ∧ T = ⋂₀ S

/-- A subset is saturated under connected components. -/
@[stacks 04PL "unions of connected components"]
def IsConnectedComponentSaturated (T : Set X) : Prop :=
  ∀ x ∈ T, connectedComponent x ⊆ T

end Set

open TopologicalSpace

lemma preconnectedSpace_iff_clopens {α : Type*} [TopologicalSpace α] :
    PreconnectedSpace α ↔ ∀ x : Clopens α, x = ⊥ ∨ x = ⊤ := by
  simpa [preconnectedSpace_iff_clopen, Clopens.ext_iff] using
    ⟨fun hs ⟨x, hx⟩ ↦ hs x hx, fun h s hs ↦ h ⟨s, hs⟩⟩

lemma preconnectedSpace_iff_univ_clopens_eq_pair {α : Type*} [TopologicalSpace α] :
    PreconnectedSpace α ↔ Set.univ (α := Clopens α) = {⊥, ⊤} := by
  simp [preconnectedSpace_iff_clopens, Set.ext_iff]

lemma TopologicalSpace.Clopens.nontrivial_iff {α : Type*} [TopologicalSpace α] :
    Nontrivial (Clopens α) ↔ Nonempty α :=
  ⟨fun _ ↦ by simpa [-top_ne_bot, Clopens.ext_iff] using top_ne_bot (α := Clopens α), fun _ ↦
    ⟨⊤, ⊥, by simp [Clopens.ext_iff]⟩⟩

theorem connectedSpace_iff_isSimpleOrder_clopens {α : Type*} [TopologicalSpace α] :
    ConnectedSpace α ↔ IsSimpleOrder (Clopens α) := by
  simp [connectedSpace_iff, preconnectedSpace_iff_clopens, isSimpleOrder_iff, and_comm,
    TopologicalSpace.Clopens.nontrivial_iff]
