/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Irreducible

/-!
# Irreducible components through a point

This file defines the set of irreducible components of a topological space
that contain a specified point.
-/

@[expose] public section

universe u

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- The irreducible components of a topological space that contain a specified point. -/
def irreducibleComponentsAt (x : X) : Set (irreducibleComponents X) :=
  {Z | x ∈ (Z : Set X)}

end TopologicalSpace
