/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries.Morphism
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Nonconstant

/-!
# Linear pencils and maps to the projective line

A base-point-free linear pencil gives a map to the projective line.
This module re-exports the projective-line chart coordinates, maps on
function fields of integral schemes, and the degree of a finite extension
of function fields. It also exports the predicate for a morphism to have
two source points with distinct images.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSeries

end AlgebraicGeometry.LinearSeries
