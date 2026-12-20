/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Underlying homotopy equivalences of simplicial modules

This file specializes the functorial detection theorem to the additive-group forgetful functor
from modules.  The morphism property is a reusable owner; its alternating-face and normalized
Moore consequences are separate symmetric inclusions.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open AlgebraicTopology

universe u v

namespace CategoryTheory.SimplicialObject.ModuleCat.underlying

/-- Simplicial module maps that become homotopy equivalences after forgetting to simplicial
sets. -/
@[stacks 08P2 "underlying homotopy equivalences of simplicial modules"]
def homotopyEquivalences (R : Type u) [Ring R] :
    MorphismProperty (SimplicialObject (ModuleCat.{v} R)) :=
  AddCommGrp.underlying.homotopyEquivalences.inverseImage
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ (ModuleCat.{v} R)
      AddCommGrpCat.{v}).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))

namespace homotopyEquivalences

namespace alternatingFace

end alternatingFace

namespace normalizedMoore

end normalizedMoore

end homotopyEquivalences

end CategoryTheory.SimplicialObject.ModuleCat.underlying
