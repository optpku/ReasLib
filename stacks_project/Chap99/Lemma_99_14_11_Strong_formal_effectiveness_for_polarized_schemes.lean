/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Polarized.FormalSystem.Algebraization

/-!
# Strong formal effectiveness for polarized schemes

Algebraization of a cartesian tower of proper flat finite-presentation schemes
with compatible invertible modules, ample at the first stage, over the spectrum
of a sequential inverse limit of rings.

Lean stage `0` corresponds to source stage `1`; initial-stage ampleness is
the source hypothesis that `L_1` is ample on `X_1`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 99.14.11 (Strong formal effectiveness for polarized schemes): A compatible polarized formal system admits algebraization. -/

