/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein

/-!
# Base change of Gorenstein morphisms of algebraic spaces

In a cartesian square of algebraic spaces, Gorensteinness at a point ascends
along a locally finite-type base change when the original morphism has
locally Noetherian fibres, and descends if either the original morphism is
flat at the image point or the base morphism is flat at the image of the
chosen point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GorensteinAt

end AlgebraicGeometry.AlgebraicSpace.GorensteinAt
