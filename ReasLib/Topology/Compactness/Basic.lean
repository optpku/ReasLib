/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactness.Compact

/-!
# Quasi-compactness and noncompactness

`TopologicalSpace.IsQuasiCompact` expresses that every open cover of the whole space
has a finite subcover, with no separation hypothesis. The module also gives the
negation of `CompactSpace` from a `NoncompactSpace` instance.
-/

@[expose] public section

universe u

namespace TopologicalSpace

/-- A topological space is quasi-compact if every open cover has a finite subcover,
without any separation assumption. -/
def IsQuasiCompact (X : Type u) [TopologicalSpace X] : Prop :=
  IsCompact (Set.univ : Set X)

end TopologicalSpace

/-- A noncompact topological space cannot be compact. -/
theorem NoncompactSpace.not_compactSpace {X : Type*} [TopologicalSpace X]
    [NoncompactSpace X] : ¬ CompactSpace X :=
  not_compactSpace_iff.mpr (inferInstance : NoncompactSpace X)
