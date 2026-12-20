/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.LocallyClosed
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Arbitrary Unions of Locally Closed Subsets

This leaf owns the arbitrary, pointwise geometric notion of a union of
locally closed subsets.  It deliberately has no finite or constructible
dependency, so it can be used by local and geometric arguments on its own.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

/-- Lemma 5.18.5: a subset is a union of locally closed subsets when it is the
set union of some family of locally closed subsets. -/
@[stacks 005X]
def IsUnionOfLocallyClosed (T : Set X) : Prop :=
  ∃ S : Set (Set X), (∀ Z ∈ S, IsLocallyClosed Z) ∧ T = ⋃₀ S

