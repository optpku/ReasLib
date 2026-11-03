/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.Adams.Total
public import ReasLib.AlgebraicGeometry.ChernClass.Adams.ChernCharacter
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v w x

/- Lemma 45.12.5 (1): the second Adams operation multiplies the degree-`i`
coefficient of a total Chern class by `2 ^ i`. -/

/- Lemma 45.12.5 (2): the second Adams operation multiplies the degree-`i`
coefficient of a Chern character by `2 ^ i`. -/

