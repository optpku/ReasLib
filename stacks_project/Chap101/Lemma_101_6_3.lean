/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.Monomorphism
import StacksCheckRecall

/-!
# First and second diagonals of morphisms of algebraic stacks

A morphism of algebraic stacks is a monomorphism if and only if its first
diagonal is an isomorphism of stacks, and is representable by algebraic
spaces if and only if that first diagonal is a monomorphism. The second
diagonal is always a monomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

/- Lemma 101.6.3 (1): a morphism `f : X ⟶ Y` of algebraic stacks is a
monomorphism if and only if the first diagonal `Hom.diagonal f` is an
isomorphism of stacks. -/

/- Lemma 101.6.3 (2): a morphism `f : X ⟶ Y` of algebraic stacks is
representable by algebraic spaces if and only if the first diagonal
`Hom.diagonal f` is a monomorphism. -/

/- Lemma 101.6.3 (3): the second diagonal
`Hom.diagonal (Hom.diagonal f)` of a morphism of algebraic stacks is always
a monomorphism. -/

