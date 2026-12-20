/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Refining Opens and Open Covers by Bases

Canonical decompositions of opens, and refinements of indexed open covers, by members of a
topological basis.
-/

@[expose] public section

universe u v

open Set

namespace TopologicalSpace.IsTopologicalBasis

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.IsTopologicalBasis

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- An open set is the union of basis members contained in it when a set family
    consists of open sets and refines every open neighborhood. -/
theorem open_eq_sUnion_basis_subsets {B : Set (Set X)} (hB_open : ∀ V ∈ B, IsOpen V)
    (hB_basis : ∀ x (U : Set X), x ∈ U → IsOpen U → ∃ V ∈ B, x ∈ V ∧ V ⊆ U)
    {U : Set X} (hU : IsOpen U) :
    U = ⋃₀ {V ∈ B | V ⊆ U} := by
  simpa using (isTopologicalBasis_of_isOpen_of_nhds hB_open hB_basis).open_eq_sUnion' hU

end TopologicalSpace

namespace TopologicalSpace.Opens

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.Opens
