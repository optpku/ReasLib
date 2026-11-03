/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Diagonals of morphisms of algebraic stacks

The relative 2-diagonal of a morphism of algebraic stacks is representable by
algebraic spaces and locally of finite type in the scheme-slice sense.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry.Groupoids.Hom
