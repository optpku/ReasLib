/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected Unions of Irreducible Components

This module records the finite irreducible-component deletion consequence of
connectedness.
-/

@[expose] public section

universe u

open Set

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X]

