/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.TrivialKanFibration
import StacksCheckRecall

/-!
@stack 08NL

# Definition 14.30.1 compatibility facade

The canonical owner is `SSet.modelCategoryQuillen.I.rlp`; ReasLib also exports its equivalent
vertex-surjectivity and positive-dimensional boundary-filling interface.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial
open SSet.modelCategoryQuillen

universe u

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/- The canonical morphism-property owner for trivial Kan fibrations. -/
@[stacks 08NL "Definition 14.30.1"]
#check (I.rlp f : Prop)

/- Definition 14.30.1: a trivial Kan fibration is surjective on vertices and has every
positive-dimensional boundary filler. -/

#check @MorphismProperty.rlp_of_isIso
