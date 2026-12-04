/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Imports for degrees of morphisms of curves

This module re-exports curves over a field, the function fields of schemes,
and the algebra structures on function fields induced by the base field.
It also makes the underlying maps of scheme morphisms and finite-dimensional
linear algebra available for expressing degrees via function field extensions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {X Y : SchemeOverField k} [Curve X] [Curve Y]

end AlgebraicGeometry.SchemeOverField
