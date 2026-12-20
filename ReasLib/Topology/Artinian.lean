/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sets.Closeds

/-!
# Artinian topological spaces

A topological space is Artinian if every ascending chain of closed subsets
eventually stabilizes. `TopologicalSpace.ArtinianSpace` expresses this as
well-foundedness of strict reverse inclusion on `Closeds X`.
-/

@[expose] public section

namespace TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A topological space is Artinian when its closed subsets satisfy the ascending chain
condition. -/
abbrev ArtinianSpace (X : Type u) [TopologicalSpace X] : Prop :=
  WellFoundedGT (Closeds X)

end TopologicalSpace
