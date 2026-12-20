/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy
public import ReasLib.CategoryTheory.HomRel.Functor
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The simplicial homotopy congruence

The zigzag simplicial homotopy relation is isolated here so that both the homotopy category and
homotopy-equivalence APIs can depend on the relation without depending on one another.
-/

@[expose] public section

universe u v u' v'

namespace CategoryTheory.SimplicialObject

/-- The hom-set relation on simplicial objects given by zigzag simplicial homotopy. -/
@[stacks 08RJ "simplicial homotopy congruence relation"]
def homotopyRel (C : Type u) [Category.{v} C] : HomRel (SimplicialObject C) :=
  fun _ _ ↦ Homotopic

namespace homotopyRel

namespace whiskeringRight

end whiskeringRight

end homotopyRel

end CategoryTheory.SimplicialObject
