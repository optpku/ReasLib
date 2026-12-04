/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.ProperIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product

/-!
# Proper intersections of algebraic cycles

This module re-exports proper intersection for algebraic cycles, tested on the
closures of pairs of points with nonzero coefficients. It also exports the
expected intersection dimension of two integral closed subschemes of a
variety, the sum of their dimensions minus the dimension of the ambient variety.
The imports also cover point closures, cycles of fixed dimension, and products
of schemes over a field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Scheme.{u}}

end AlgebraicGeometry.AlgebraicCycle
