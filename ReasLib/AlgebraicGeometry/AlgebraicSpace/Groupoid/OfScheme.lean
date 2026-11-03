/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Representable

/-!
# Groupoid schemes as groupoids in algebraic spaces

A groupoid scheme over `S` determines a groupoid in algebraic spaces over `S`
by applying `ofOver` to the object scheme, arrow scheme, and structure maps.
The represented endpoints are transparent to inference, so morphism properties
transfer through the generic instances for represented scheme morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
