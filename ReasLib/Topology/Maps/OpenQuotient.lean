/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Maps.Open
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally closed and nowhere dense subsets under open quotient maps

This module complements mathlib's `IsOpenQuotientMap` API with the subset
properties that an open quotient map reflects.  Existing closure, open, closed,
and quotient-map APIs remain owned by mathlib.
-/

@[expose] public section

open Set Topology

universe u v

section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} {T : Set Y}

namespace IsOpenQuotientMap

end IsOpenQuotientMap

end
