/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Category.Profinite.Basic
public import ReasLib.Topology.ConnectedComponents.Clopen

/-!
# Closed points and connected components

The canonical map from closed points to connected components and the unique
closed-point specialization criterion.
-/

@[expose] public section

open Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

namespace ConnectedComponents

/-- The canonical composition `closedPoints X → X → ConnectedComponents X`. -/
abbrev fromClosedPoints : closedPoints X → ConnectedComponents X :=
  fun point ↦ mk (point : X)

end ConnectedComponents

/-- Every point of a topological space specializes to a unique closed point. -/
def HasUniqueClosedPointSpecialization (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ point : X, ∃! closedPoint, closedPoint ∈ closedPoints X ∧ point ⤳ closedPoint

