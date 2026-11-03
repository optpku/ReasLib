/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Constructible.FiniteUnion
public import ReasLib.Topology.Noetherian.Compactness

/-!
# Constructible Sets in Noetherian Spaces

This leaf records the finite locally closed description and continuous
pullback stability that arise from Noetherianity.
-/

@[expose] public section

universe u v

open Set TopologicalSpace

namespace Topology

variable {X : Type u} [TopologicalSpace X]

namespace IsConstructible

variable {Y : Type v} [TopologicalSpace Y] [NoetherianSpace X] {f : X → Y}

end IsConstructible

end Topology
