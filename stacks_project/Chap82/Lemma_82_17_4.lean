/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.Torsor.DivisorCycle
import StacksCheckRecall

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 82.17.4. In Situation 82.2.1, for good integral `X / B`, an invertible
module `L`, and a nonzero meromorphic section `s`, pullback of `div_L(s)` along
its canonical multiplicative torsor is the divisor of the pulled-back section
viewed as a meromorphic function through the tautological trivialization.
Regularity expresses nonvanishing for an invertible module on integral `X`. -/

