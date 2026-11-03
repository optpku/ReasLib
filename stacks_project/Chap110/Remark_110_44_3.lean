/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Excellent.NonExcellentRegular
import StacksCheckRecall

universe u

open IsLocalRing

/- Remark 110.44.3: non-excellent regular local rings whose residue fields have a finite
`p`-basis can be constructed even in the function field of `ℙ²` over an algebraically closed
field `k` of characteristic `p`. The function field of `ℙ²` is identified with
`FractionRing (MvPolynomial (Fin 2) k)`. See DS18, §4.1. -/

