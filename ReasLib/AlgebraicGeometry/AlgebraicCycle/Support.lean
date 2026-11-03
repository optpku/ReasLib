/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Topology.Sets.Closeds

@[expose] public section

open Set Topology TopologicalSpace

universe u v

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Type u} [TopologicalSpace X] {R : Type v} [Zero R]

/-- The geometric support of a locally supported function is the union of the closures of the points
where its coefficient is nonzero. -/
def geometricSupport (α : Function.locallyFinsupp X R) : Set X :=
  ⋃ x ∈ Function.support α, closure {x}

end AlgebraicGeometry.AlgebraicCycle
