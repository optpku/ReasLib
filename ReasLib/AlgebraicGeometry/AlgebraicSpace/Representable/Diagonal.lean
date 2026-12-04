/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable

/-!
# Diagonals and representability by algebraic spaces

This module reexports categorical diagonal constructions and representability by algebraic
spaces for morphisms of presheaves on schemes over a base scheme. Such a morphism is
representable by algebraic spaces if every pullback along a map from a representable
presheaf to its target is an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.representableByAlgebraicSpaces

end AlgebraicGeometry.AlgebraicSpace.representableByAlgebraicSpaces
