/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.Proper
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 75.7.8: in a cartesian diagram of algebraic spaces over a scheme `S`
with `f : X ⟶ Y` locally of finite type, if `F` is a finite type quasi-coherent
`𝒪_X`-module whose support is proper over `Y`, then the support of
`(pullback g').obj F` is proper over `Y'`. -/

