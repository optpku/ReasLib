/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.Factorization

/-!
# Factorization through a substack

Given a morphism of categories fibred in groupoids and a property of objects
in its target, `FactorsThrough` asserts that every object in the image
satisfies the property. For a substack specified by such a property, this
expresses that the morphism lands in the substack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Substack

variable {S : Scheme.{u}}

/-- A morphism factors through an object property when all its image objects satisfy it. -/
def FactorsThrough {X Y : GroupoidsOver S} (f : Y ⟶ X)
    (Q : ObjectProperty X.total) : Prop :=
  ∀ y, Q ((toFunctor f).obj y)

end AlgebraicGeometry.AlgebraicStack.Substack
