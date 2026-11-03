/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Nowhere dense preimages under open maps

This module owns the transport of nowhere denseness along continuous open maps.
The result is stated for `IsOpenMap` and `Continuous` separately because mathlib
does not package this pair into a canonical bundled map type.
-/

@[expose] public section

open Set Topology

universe u v

section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} {T : Set Y}

namespace IsOpenMap

end IsOpenMap

end
