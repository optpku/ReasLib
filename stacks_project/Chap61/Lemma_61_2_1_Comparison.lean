/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.ConnectedComponents.ClosedPoints

/-!
# Closed points compared with connected components

The canonical map `closedPoints X → ConnectedComponents X` and the unique
closed-point specialization criterion.
-/

@[expose] public section

open Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

#check (ConnectedComponents.fromClosedPoints : closedPoints X → ConnectedComponents X)

#check (HasUniqueClosedPointSpecialization X : Prop)

