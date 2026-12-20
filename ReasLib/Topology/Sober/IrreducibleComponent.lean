/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sober

/-!
# Generic points of irreducible components of a subset
-/

@[expose] public section

universe u

namespace IsGenericPoint

/-- A point `x` is a generic point of an irreducible component of a subset `T`. -/
def ofIrreducibleComponent {X : Type u} [TopologicalSpace X] (x : X) (T : Set X) : Prop :=
  ∃ hx : x ∈ T, (⟨x, hx⟩ : T) ∈ genericPoints T

end IsGenericPoint
