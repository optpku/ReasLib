/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Set.Card
public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import ReasLib.AlgebraicGeometry.NumericalType.Minimality
public import ReasLib.AlgebraicGeometry.NumericalType.TopologicalGenus
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex
public import ReasLib.AlgebraicGeometry.NumericalType.Diagonal
public import ReasLib.AlgebraicGeometry.NumericalType.IntersectionBounds
public import ReasLib.AlgebraicGeometry.NumericalType.ProperSubgraphClassification

/-!
# Invariants and configurations of numerical types

This module re-exports the genus, minimality, and topological genus defined
from the intersection graph. It also brings together matrix tools for
intersection data, the condition for a genus-zero component to be a
`(-2)`-index, and configurations of proper subgraphs.
-/

@[expose] public section

namespace NumericalType

end NumericalType
