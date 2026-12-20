/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Opens

/-!
# Locally Noetherian Spaces

This leaf extends Mathlib's global `TopologicalSpace.NoetherianSpace` with
the local form and its basic permanence and consequence API.
-/

@[expose] public section

universe u v

open Topology

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- A topological space is locally Noetherian if every point has an open
neighbourhood whose induced topology is Noetherian. -/
@[stacks 0051 "locally Noetherian topological spaces"]
class LocallyNoetherianSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every point lies in an open Noetherian subspace. -/
  exists_open (x : X) : ∃ U : Opens X, x ∈ U ∧ NoetherianSpace U

/-- The defining open-neighbourhood condition for a locally Noetherian space. -/
theorem locallyNoetherianSpace_iff :
    LocallyNoetherianSpace X ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ NoetherianSpace U :=
  ⟨fun h => h.exists_open, fun h => ⟨h⟩⟩

end TopologicalSpace
