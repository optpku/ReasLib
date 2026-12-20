/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy equivalences detected by an underlying simplicial set

Any functor to types sends simplicial objects and their morphisms to simplicial sets. This leaf
owns the inverse-image property for maps that become simplicial homotopy equivalences,
independently of any algebraic structure later used to study those maps.
-/

@[expose] public section

open CategoryTheory

universe v u w v' u'

namespace CategoryTheory.SimplicialObject.Underlying

variable {A : Type u} [Category.{v} A]

/-- The morphism property of simplicial maps that become homotopy equivalences after applying
`U : A ⥤ Type w` degreewise. -/
@[stacks 08P2 "homotopy equivalences detected by an underlying simplicial set"]
def homotopyEquivalences (U : A ⥤ Type w) :
    MorphismProperty (SimplicialObject A) :=
  (SimplicialObject.homotopyEquivalences (Type w)).inverseImage
    ((SimplicialObject.whiskering A (Type w)).obj U)

end CategoryTheory.SimplicialObject.Underlying
