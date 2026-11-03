/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Devissage
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 30.12.3: on a Noetherian scheme, every coherent `𝒪_X`-module has a finite
filtration by coherent submodules whose successive quotients are pushforwards of nonzero coherent
ideal sheaves on integral closed subschemes. -/

