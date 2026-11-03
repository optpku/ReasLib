/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.NoetherianSpace
public import ReasLib.Topology.IrreducibleComponents.Equiv

/-!
# Neighbourhoods from Irreducible Components

This module provides the canonical neighbourhood obtained by removing every irreducible component
that does not contain a chosen point.
-/

@[expose] public section

universe u

open Set

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- The component neighbourhood of `x` consists of the points lying on no irreducible component
that misses `x`. This construction does not require a finite component family; finiteness enters
only when proving openness. -/
def irreducibleComponentNeighborhood (x : X) : Set X :=
  (⋃₀ {Z : Set X | Z ∈ irreducibleComponents X ∧ x ∉ Z})ᶜ

end TopologicalSpace
