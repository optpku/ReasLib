/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex

@[expose] public section

namespace NumericalType

/-- Two ordered vertices form an edge of the forked chain on `t + 1` vertices
when they are consecutive before the last vertex, or when they form the final
branch from vertex `t - 2` to vertex `t`. -/
public def IsForkEdge (t : ℕ) (r s : Fin (t + 1)) : Prop :=
  (r.val + 1 = s.val ∧ s.val < t) ∨
    (r.val + 2 = s.val ∧ s.val = t)

end NumericalType
