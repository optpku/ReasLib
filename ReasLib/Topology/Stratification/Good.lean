/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Stratification.Partition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Frontier conditions on locally closed partitions
-/

@[expose] public section

universe u

open Set TopologicalSpace

namespace LocallyClosedPartition

variable {X : Type u} [TopologicalSpace X]

/-- A locally closed partition satisfies the frontier condition when a part meeting the closure of
another is contained in that closure. -/
@[stacks 09Y0 "good stratifications"]
structure IsGood (P : LocallyClosedPartition X) : Prop where
  /-- A part meeting the closure of another part lies in that closure. -/
  frontier_condition (S T : P.toSet) (hST : ((S : Set X) ∩ closure (T : Set X)).Nonempty) :
    (S : Set X) ⊆ closure (T : Set X)

end LocallyClosedPartition
