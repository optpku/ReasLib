/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.Representable
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 101.3.4 (1): let `f : X ⟶ Y` be a morphism of algebraic stacks
representable by algebraic spaces. Then the relative 2-diagonal
`Hom.diagonal f : X ⟶ X ×_Y X` is representable by schemes. -/

/- Lemma 101.3.4 (2): let `f : X ⟶ Y` be a morphism of algebraic stacks
representable by algebraic spaces. Then the relative 2-diagonal
`Hom.diagonal f : X ⟶ X ×_Y X` is locally of finite type. -/

/- Lemma 101.3.4 (3): let `f : X ⟶ Y` be a morphism of algebraic stacks
representable by algebraic spaces. Then the relative 2-diagonal
`Hom.diagonal f : X ⟶ X ×_Y X` is a monomorphism. -/

/- Lemma 101.3.4 (4): let `f : X ⟶ Y` be a morphism of algebraic stacks
representable by algebraic spaces. Then the relative 2-diagonal
`Hom.diagonal f : X ⟶ X ×_Y X` is separated. -/

/- Lemma 101.3.4 (5): let `f : X ⟶ Y` be a morphism of algebraic stacks
representable by algebraic spaces. Then the relative 2-diagonal
`Hom.diagonal f : X ⟶ X ×_Y X` is locally quasi-finite. -/

