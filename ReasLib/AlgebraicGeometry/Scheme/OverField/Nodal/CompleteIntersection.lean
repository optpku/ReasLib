/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.CompleteIntersection
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.FittingIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Complete intersection methods for nodal curves

This module re-exports material on nodal and complete intersection schemes over
a field. It also brings together Fitting ideals of differentials, unramified
morphisms, and equidimensionality of irreducible components.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry RelativeDerivation

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
