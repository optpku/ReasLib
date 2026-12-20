/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Interference graphs

`interferenceGraph` turns a binary interference relation into a simple graph.
Distinct vertices are adjacent when interference holds in either direction.
For a symmetric relation, testing interference in one direction suffices.
-/

public section

namespace SimpleGraph

/-- The undirected graph induced by an interference relation on a vertex type. -/
def interferenceGraph {α : Type*} (interferes : α → α → Prop) : SimpleGraph α :=
  SimpleGraph.fromRel interferes

/-- Adjacency in the interference graph means distinct vertices interfere in one direction. -/
theorem interferenceGraph_adj_iff
    {α : Type*} {interferes : α → α → Prop} {i j : α} :
    (interferenceGraph interferes).Adj i j ↔ i ≠ j ∧ (interferes i j ∨ interferes j i) := by
  simpa only [interferenceGraph] using SimpleGraph.fromRel_adj interferes i j

/-- For a symmetric interference relation, adjacency is interference between distinct vertices. -/
theorem interferenceGraph_adj_iff_of_symmetric
    {α : Type*} {interferes : α → α → Prop} (h_symm : Std.Symm interferes) {i j : α} :
    (interferenceGraph interferes).Adj i j ↔ i ≠ j ∧ interferes i j := by
  rw [interferenceGraph_adj_iff]
  constructor
  · rintro ⟨hne, hij | hji⟩
    · exact ⟨hne, hij⟩
    · exact ⟨hne, h_symm.symm _ _ hji⟩
  · rintro ⟨hne, hij⟩
    exact ⟨hne, Or.inl hij⟩

end SimpleGraph

end
