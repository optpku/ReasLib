/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.BaseChange.Bijective
import StacksCheckRecall

/-!
# Lemma 15.90.2 (05E9)

The tensor-unit criterion is recalled from the canonical ideal-power torsion
base-change API.

@stack 05E9
-/

@[expose] public section

/- Lemma 15.90.2 (05E9): under flat faithful base change, the tensor unit is
bijective on every ideal-power torsion module exactly when the quotient map
modulo `I` is bijective. -/

