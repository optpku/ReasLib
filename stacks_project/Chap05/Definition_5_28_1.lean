/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Stratification.Partition
import StacksCheckRecall

@[expose] public section

universe u

/- Definition 5.28.1: locally closed partitions are owned by the reusable topology API. -/
@[stacks 09XZ "locally closed parts"]
#check (LocallyClosedPartition : (X : Type u) → [TopologicalSpace X] → Type u)

/- The source refinement relation uses the explicit partition-refinement order. -/

