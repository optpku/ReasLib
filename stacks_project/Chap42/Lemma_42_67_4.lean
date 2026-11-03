/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatBaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Dimension-shifted flat base change sends rational boundaries to rational boundaries. -/

/- Lemma 42.67.4: in Situation 42.67.1, dimension-shifted flat base change
descends to an additive homomorphism from degree-`k` Chow groups of `X` to
degree-`k + c` Chow groups of its canonical pullback to `S'`. -/

/- Dimension-shifted flat base change on Chow groups is computed on cycle
representatives by cycle-level base change followed by passage to the Chow class. -/

