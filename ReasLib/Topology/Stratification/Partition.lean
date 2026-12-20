/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Separation.Basic

/-!
# Locally closed partitions

This module refines Mathlib's `Setoid.Partitions` with the topological condition that every
part is locally closed.  The underlying partition remains directly accessible, so ordinary
partition and refinement APIs continue to apply.
-/

@[expose] public section

universe u

open Set

/-- A partition of a topological space whose parts are all locally closed. -/
@[stacks 09XZ "locally closed parts"]
structure LocallyClosedPartition (X : Type u) [TopologicalSpace X] where
  /-- The underlying set-theoretic partition. -/
  toPartitions : Setoid.Partitions X
  /-- Every part of the underlying partition is locally closed. -/
  locallyClosed (s : toPartitions.toSet) : IsLocallyClosed (s : Set X)

namespace LocallyClosedPartition

variable {X : Type u} [TopologicalSpace X]

/-- The set of parts of a locally closed partition. -/
abbrev toSet (P : LocallyClosedPartition X) : Set (Set X) :=
  P.toPartitions.toSet

/-- A part of a locally closed partition is locally closed as a subset of the ambient space. -/
theorem locallyClosed_of_mem (P : LocallyClosedPartition X) {s : Set X} (hs : s ∈ P.toSet) :
    IsLocallyClosed s :=
  P.locallyClosed ⟨s, hs⟩

/-- The parts of a locally closed partition form a set-theoretic partition. -/
theorem isPartition (P : LocallyClosedPartition X) : Setoid.IsPartition P.toSet :=
  P.toPartitions.isPartition

end LocallyClosedPartition
