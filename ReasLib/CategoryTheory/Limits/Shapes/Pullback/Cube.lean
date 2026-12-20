/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The pullback cube comparison

For maps from `Y`, `X`, and `Z'` to `Z`, first pull back `Y` and `X` along
`Z' ⟶ Z` and then take the pullback of the resulting objects over `Z'`.
The morphism `CategoryTheory.Limits.pullback.cubeMap` compares this iterated
pullback to the pullback of `Y` and `X` over `Z`. It is induced by the
composite projections to `Y` and `X`, which agree after composition to `Z`.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.Limits.pullback

variable {C : Type u} [Category.{v} C] {Y Z Z' X : C}
variable (yZ : Y ⟶ Z) (z'Z : Z' ⟶ Z) (f : X ⟶ Z)
variable [HasPullback yZ z'Z] [HasPullback f z'Z] [HasPullback yZ f]
variable [HasPullback (pullback.snd yZ z'Z) (pullback.snd f z'Z)]

/-- The canonical comparison from the iterated pullback over `Z'` to the pullback over `Z`,
induced by the projections to `Y` and `X`. -/
def cubeMap :
    pullback (pullback.snd yZ z'Z) (pullback.snd f z'Z) ⟶ pullback yZ f :=
  pullback.map (pullback.snd yZ z'Z) (pullback.snd f z'Z) yZ f
    (pullback.fst yZ z'Z) (pullback.fst f z'Z) z'Z
    pullback.condition.symm pullback.condition.symm

end CategoryTheory.Limits.pullback
