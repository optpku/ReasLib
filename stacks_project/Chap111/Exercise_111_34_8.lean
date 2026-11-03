/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineLine.FpTAway
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

/- Exercise 111.34.8: for a prime `p`, the localized affine scheme contains a closed
subscheme whose structural morphism to `Spec (Polynomial (ZMod p))` is finite and
surjective. -/

