/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally Closed Subspaces of Sober Spaces

This module provides the quasi-sobriety and sobriety components of a locally
closed subspace.
-/

@[expose] public section

universe u

open Set Topology

variable {X : Type u} [TopologicalSpace X] {Y : Set X}

