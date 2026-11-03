/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected Components under Finite Fibers

This module records finite-fiber consequences for open and closed maps over a
connected target.
-/

@[expose] public section

universe u v

open Set Topology

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [ConnectedSpace Y] {f : X → Y}

namespace IsOpenMap

end IsOpenMap
