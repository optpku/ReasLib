/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Composition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.32.6: in Situation 48.16.1, for composable morphisms `f : X ⟶ Y` and
`g : Y ⟶ Z` of `FTS_S`, compactly supported derived pushforward is strictly
functorial: `Rg_! ∘ Rf_! = R(g ∘ f)_!`. -/

