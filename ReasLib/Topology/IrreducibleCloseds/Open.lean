/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.KrullDimension
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Open Restriction of Irreducible Closed Subsets

This module specializes Mathlib's open-embedding order isomorphism to the subtype of an open set.
-/

@[expose] public section

universe u

open Set TopologicalSpace Order

variable {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace.IrreducibleCloseds

end TopologicalSpace.IrreducibleCloseds
