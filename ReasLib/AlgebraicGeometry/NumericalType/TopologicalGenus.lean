/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Graph

@[expose] public section

namespace NumericalType

/-- The topological genus of a numerical type. -/
public def topologicalGenus (T : NumericalType) : ℕ :=
  T.edgeCount + 1 - T.n

end NumericalType
