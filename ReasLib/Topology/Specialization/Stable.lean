/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed Closed Presentations

Specialization-stable subsets admit a directed presentation by bundled closed
subsets.  The bundled `Closeds` index avoids a parallel closed-set predicate.
-/

@[expose] public section

universe u

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

