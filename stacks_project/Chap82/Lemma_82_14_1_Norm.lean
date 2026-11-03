/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Norm

/-!
# Function-field norms of morphisms of integral algebraic spaces

The induced rational-function map, explicit algebra, and unit norm are provided
by their mathematical owners. The checks below record their complete interfaces.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

universe u

