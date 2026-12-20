/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Graph

/-!
# Topological genus of a numerical type

`NumericalType.topologicalGenus` computes the graph genus by subtracting
the number of vertices from one plus the number of edges. The vertices
are the indices of the numerical type, and each pair of distinct indices
with positive intersection contributes one edge. The formula gives the
cycle rank of this connected graph.
-/

@[expose] public section

namespace NumericalType

/-- The topological genus of a numerical type. -/
public def topologicalGenus (T : NumericalType) : ℕ :=
  T.edgeCount + 1 - T.n

end NumericalType
