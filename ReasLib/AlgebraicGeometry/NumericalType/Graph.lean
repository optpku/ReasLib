/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex

/-!
# Intersection graphs of numerical types

The vertices of `NumericalType.intersectionGraph` index the components. Two
distinct vertices are adjacent when their intersection number is positive.
`NumericalType.edgeCount` counts these pairs once by requiring the first index
to be smaller than the second.
-/

@[expose] public section

namespace NumericalType

/-- The simple graph whose edges are the positive off-diagonal intersections of a numerical type. -/
public def intersectionGraph (T : NumericalType) : SimpleGraph (Fin T.n) :=
  SimpleGraph.fromRel fun i j ↦ 0 < T.intersection i j

/-- The number of pairs `i < j` with positive intersection in a numerical type. -/
public def edgeCount (T : NumericalType) : ℕ :=
  ((Finset.univ : Finset (Fin T.n × Fin T.n)).filter fun ij ↦
    ij.1 < ij.2 ∧ 0 < T.intersection ij.1 ij.2).card

end NumericalType
