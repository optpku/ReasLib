/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FinitePresentation.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 74.6.7: for a finite morphism of finite presentation `f : X ⟶ Y` of
algebraic spaces over a scheme `S`, a quasi-coherent `𝒪_X`-module `ℱ` is of
finite presentation if and only if `(pushforward f).obj ℱ` is of finite
presentation as an `𝒪_Y`-module. -/

