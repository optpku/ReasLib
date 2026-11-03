/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

universe u

namespace TopologicalGroup

/-- A topological group is topologically finitely generated when it has a dense finitely generated
subgroup. -/
def IsFinitelyGenerated (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ H : Subgroup G, H.FG ∧ Dense (H : Set G)

end TopologicalGroup
