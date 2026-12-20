/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Topological finite generation

`TopologicalGroup.IsFinitelyGenerated` means that the group has a dense
finitely generated subgroup. Equivalently, some finite set of elements
generates a subgroup whose closure is the whole group.
-/

@[expose] public section

universe u

namespace TopologicalGroup

/-- A topological group is topologically finitely generated when it has a dense finitely generated
subgroup. -/
def IsFinitelyGenerated (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ H : Subgroup G, H.FG ∧ Dense (H : Set G)

end TopologicalGroup
