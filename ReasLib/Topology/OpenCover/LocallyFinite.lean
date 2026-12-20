/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Sets.OpenCover

/-!
# Locally finite open covers

This module records the canonical open-subset presentation of a locally finite open cover:
`IsOpenCover U ∧ LocallyFinite (Opens.asSets U)`, together with the useful neighborhood
computation API.
-/

@[expose] public section

universe u v

open TopologicalSpace

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

namespace TopologicalSpace

namespace Opens

/-- A family of open subsets viewed as its family of underlying sets. -/
abbrev asSets (U : ι → Opens X) : ι → Set X := fun i ↦ U i

/-- Two open subsets meet when their underlying sets are not disjoint. -/
abbrev Meets (U V : Opens X) : Prop := ¬ Disjoint (U : Set X) (V : Set X)

end Opens

end TopologicalSpace

namespace LocallyFinite

open TopologicalSpace.Opens

end LocallyFinite

namespace TopologicalSpace

open Opens

end TopologicalSpace
