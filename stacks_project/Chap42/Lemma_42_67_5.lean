/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import stacks_project.Chap42.Lemma_42_67_5_Instances
import stacks_project.Chap42.Lemma_42_67_5_ChowPullback

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 42.67.5 (1): the canonical base change of `f` along `g` is flat. -/
@[stacks 0FVK] #check
  (AlgebraicGeometry.Flat.instOverPullbackMap :
    ∀ {S S' : Scheme.{u}} (g : S' ⟶ S) {X Y : Over S}
      (f : X ⟶ Y) [Flat f.left],
      Flat ((Over.pullback g).map f).left)

/- Lemma 42.67.5 (2): the canonical base change of `f` along `g` has relative
dimension `r`. -/

/- Lemma 42.67.5 (3): dimension-shifted base change commutes with flat pullback
on cycle groups. -/

/- Lemma 42.67.5 (4): dimension-shifted base change commutes with flat pullback
on Chow groups. -/

