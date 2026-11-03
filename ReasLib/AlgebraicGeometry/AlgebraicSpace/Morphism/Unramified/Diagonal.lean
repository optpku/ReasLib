/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified

/-!
# Diagonal criterion for unramified morphisms of algebraic spaces

An unramified morphism of algebraic spaces has open relative diagonal, and a
locally of finite type morphism with open relative diagonal is unramified.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Unramified

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end Unramified

end AlgebraicGeometry.AlgebraicSpace
