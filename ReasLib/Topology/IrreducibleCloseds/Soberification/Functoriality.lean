/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic

/-!
# Functoriality of the Irreducible-Closed Soberification

Continuous maps induce continuous maps between soberifications, naturally with
respect to the point-closure maps.
-/

@[expose] public section

universe u v w

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

section

variable {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]

end
