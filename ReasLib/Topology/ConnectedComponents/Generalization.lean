/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Connected.Basic
public import ReasLib.Topology.ConnectedComponents.Basic

/-!
# Generalization-stability of connected components

Connected components and maximal connected subsets are stable under generalization.
-/

@[expose] public section

universe u

variable {X : Type u} [TopologicalSpace X]

