/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Underlying.KanFibration

/-!
# Trivial Kan-fibration properties detected by an underlying simplicial set

This leaf pulls the boundary-inclusion right lifting property back along an arbitrary functor to
types and compares it with the corresponding underlying Kan-fibration property.
-/

@[expose] public section

open CategoryTheory
open SSet.modelCategoryQuillen

universe v u w v' u'

namespace CategoryTheory.SimplicialObject.Underlying

variable {A : Type u} [Category.{v} A]

/-- The morphism property of simplicial maps that become trivial Kan fibrations after applying a
functor `U : A ⥤ Type w` degreewise. -/
@[stacks 08NL "trivial Kan fibrations detected by an underlying simplicial set"]
def trivialKanFibrations (U : A ⥤ Type w) :
    MorphismProperty (SimplicialObject A) :=
  I.rlp.inverseImage ((SimplicialObject.whiskering A (Type w)).obj U)

namespace trivialKanFibrations

end trivialKanFibrations

end CategoryTheory.SimplicialObject.Underlying
