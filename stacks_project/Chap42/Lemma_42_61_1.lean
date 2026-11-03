/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct
import ReasLib.AlgebraicGeometry.ChowGroup.Relative
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 42.61.1: the exterior product of cycles over a field descends through rational
equivalence in both variables to a degreewise exterior product on Chow groups. -/

