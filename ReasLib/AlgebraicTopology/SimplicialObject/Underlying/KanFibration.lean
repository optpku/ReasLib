/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kan-fibration properties detected by an underlying simplicial set

Any functor to types sends simplicial objects and their morphisms to simplicial sets. This leaf
owns the inverse-image morphism property for maps that become Kan fibrations, independently of
the algebraic structure later used to prove membership in it.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe v u w v' u'

namespace CategoryTheory.SimplicialObject.Underlying

variable {A : Type u} [Category.{v} A]

/-- The morphism property of simplicial maps that become Kan fibrations after applying a functor
`U : A ⥤ Type w` degreewise. -/
@[stacks 08P0 "Kan fibrations detected by an underlying simplicial set"]
def fibrations (U : A ⥤ Type w) : MorphismProperty (SimplicialObject A) :=
  (HomotopicalAlgebra.fibrations SSet.{w}).inverseImage
    ((SimplicialObject.whiskering A (Type w)).obj U)

end CategoryTheory.SimplicialObject.Underlying
