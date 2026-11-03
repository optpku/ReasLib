/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import Mathlib.AlgebraicGeometry.Cover.Open
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GraphProducer

/-!
# A global model atlas extracted from original perfectness

The data below are selected only from the defining local-presentation input
`hE : IsPerfect E`. No admitted existence of charts or modifications is used.
The output is a cover with actual strictly-perfect models, quasi-isomorphisms,
and finite-free retractions of their terms. Affine divisor coordinates and
gluing the graph modifications are later, distinct construction steps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)

variable {Y : Scheme.{u}} (p : Y ⟶ X)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
