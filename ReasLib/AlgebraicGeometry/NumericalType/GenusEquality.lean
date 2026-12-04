/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import ReasLib.AlgebraicGeometry.NumericalType.Minimality
public import ReasLib.AlgebraicGeometry.NumericalType.TopologicalGenus

/-!
# Numerical genus and topological genus

This module re-exports the genus formula for numerical types and the
topological genus, computed by adding one to the edge count and subtracting the
number of vertices. It also re-exports the minimality predicate, which excludes
`(-1)`-indices.
-/

namespace NumericalType

end NumericalType
