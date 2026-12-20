/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise surjections detected by a functor to types

This leaf owns the morphism property saying that a map of simplicial objects becomes degreewise
surjective after applying a functor to types. It is independent of any algebraic argument used to
deduce a lifting property from surjectivity.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w v' u'

namespace CategoryTheory.SimplicialObject.Underlying

variable {A : Type u} [Category.{v} A]

/-- The morphism property of simplicial maps that become degreewise surjective after applying
`U : A ⥤ Type w`. -/
@[stacks 08P0 "degreewise surjections detected by an underlying functor"]
def surjections (U : A ⥤ Type w) : MorphismProperty (SimplicialObject A) :=
  ((MorphismProperty.surjective (Type w)).functorCategory SimplexCategoryᵒᵖ).inverseImage
    ((SimplicialObject.whiskering A (Type w)).obj U)

namespace surjections

end surjections

end CategoryTheory.SimplicialObject.Underlying
