/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sets.OpenCover

/-!
# Bases subordinate to an open cover

This module owns the purely topological basis of opens contained in a member of an indexed open
family. It deliberately has no sheaf or category-valued hypotheses.
-/

@[expose] public section

open TopologicalSpace
open TopologicalSpace.Opens

noncomputable section

universe u v

namespace TopologicalSpace.OpenCover

variable {X : Type u} [TopologicalSpace X]
variable {ι : Type v} {U : ι → Opens X}

/-- The opens of `X` contained in at least one member of an indexed open family. -/
def subordinateOpens (U : ι → Opens X) : Set (Opens X) :=
  { W | ∃ i, W ≤ U i }

end TopologicalSpace.OpenCover
