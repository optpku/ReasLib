/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.RelativeCartier

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 42.31.1 (1): Cartier Gysin pullback after flat pullback agrees with pullback
along the restriction to the relative effective Cartier divisor. -/

/- Lemma 42.31.1 (2): capping a flat pullback with `c₁(D.associatedSheaf)` equals
the pushforward of pullback along the restriction to the divisor. -/

