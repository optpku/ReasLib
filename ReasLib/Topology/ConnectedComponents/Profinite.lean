/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Category.Profinite.Recognition
public import ReasLib.Topology.ConnectedComponents.Clopen

/-!
# Profinite Connected-Component Quotients

This module records conditions under which the canonical quotient
`ConnectedComponents X` is Hausdorff, hence admits Mathlib's bundled
profinite-space structure.
-/

@[expose] public section

universe u

open Set

variable {X : Type u} [TopologicalSpace X]

namespace ConnectedComponents

end ConnectedComponents
