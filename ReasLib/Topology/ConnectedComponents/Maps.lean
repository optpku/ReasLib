/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.ConnectedComponents.Clopen

/-!
# Maps on Connected Components

This module records how continuous maps interact with connected components, together with
hypothesis-level bridges to Mathlib's `Topology.IsCoinducing.connectedComponentsMap_bijective`
theorem.
-/

@[expose] public section

universe u v

open Set Topology

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

