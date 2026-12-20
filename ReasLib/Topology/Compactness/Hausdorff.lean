/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact Hausdorff spaces

`TopologicalSpace.IsCompactHausdorff` combines two conditions on a topological
space. Every open cover has a finite subcover, and any two distinct points have
disjoint open neighborhoods.
-/

@[expose] public section

namespace TopologicalSpace

/-- A topological space is compact Hausdorff when it is both quasi-compact and Hausdorff. -/
def IsCompactHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X

end TopologicalSpace
