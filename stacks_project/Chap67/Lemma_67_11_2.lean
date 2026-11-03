/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 67.11.2: let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of algebraic spaces
over `S`. If `f` is quasi-compact and quasi-separated, then `f_*` transforms quasi-coherent
`𝒪_X`-modules into quasi-coherent `𝒪_Y`-modules. -/

