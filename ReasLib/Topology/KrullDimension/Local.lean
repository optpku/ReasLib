/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local topological Krull dimension

This module owns the local Krull dimension of a point of a topological space and its basic
specialization and transport API.
-/

@[expose] public section

universe u v

open Set TopologicalSpace Order

variable {X : Type u} [TopologicalSpace X]

/-- The local topological Krull dimension at `x`, computed as the infimum of the dimensions of
its open neighbourhoods. -/
@[stacks 0055 "local Krull dimension at a point"]
noncomputable def topologicalKrullDimAt (x : X) : WithBot ℕ∞ :=
  ⨅ U : OpenNhdsOf x, topologicalKrullDim U

section Transport

variable {Y : Type v} [TopologicalSpace Y]

end Transport

