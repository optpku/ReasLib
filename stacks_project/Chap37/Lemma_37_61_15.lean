/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Perfect
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.61.15: if `i : Z ⟶ Y` and `j : Y ⟶ X` are immersions, `X` is locally
Noetherian, `i ≫ j` is a regular immersion, and `i` is perfect, then both `i` and `j`
are regular immersions. -/

