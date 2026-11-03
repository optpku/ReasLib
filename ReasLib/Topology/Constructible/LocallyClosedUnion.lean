/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Constructible.FiniteUnion
public import ReasLib.Topology.LocallyClosed.LocalUnion

/-!
# Constructible Locally Closed Unions

Conversions from constructible predicates to the lighter locally-closed-union
predicates belong here so the basic locally-closed API stays independent of
constructibility.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

