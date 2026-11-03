/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.Pushforward.Composition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 43.6.2: for proper morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of varieties,
successive proper pushforward on degree-`k` cycles equals pushforward along `f ≫ g`. -/

