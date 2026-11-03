/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Unramified.Diagonal
import StacksCheckRecall

/-!
# Diagonal criterion for unramified morphisms of algebraic stacks

A morphism of algebraic stacks is unramified if and only if it is locally of
finite type and its relative 2-diagonal is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Unramified

/- Lemma 101.36.9: a morphism `f : X ⟶ Y` of algebraic stacks is unramified
if and only if it is locally of finite type and its relative 2-diagonal
`Hom.diagonal f : X ⟶ X ×_Y X` is étale. -/

/- An unramified morphism of algebraic stacks is locally of finite type. -/

/- The relative 2-diagonal of an unramified morphism of algebraic stacks is
étale. -/

/- A locally of finite type morphism of algebraic stacks whose relative
2-diagonal is étale is unramified. -/

end AlgebraicGeometry.AlgebraicStack.Unramified
