/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.InvariantSubspace

/-!
# Presentations and substacks

This module re-exports the pullback of an algebraic stack presentation along a morphism
representable by algebraic spaces, where the new presentation is given by the kernel-pair
groupoid of the pulled-back atlas. It also re-exports material on factorization through
substacks and on invariant subspaces of groupoids in algebraic spaces, for which the
pullbacks along the source and target maps agree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Presentation

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack.Presentation
