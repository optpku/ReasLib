/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Polynomial.FiniteDifference
import StacksCheckRecall

open scoped BigOperators Polynomial

universe u

/- Lemma 43.15.4: if `P` has degree `r`, then its leading coefficient multiplied by
`r!` is the alternating binomial sum of the values `P.eval (t - i)` for `0 ≤ i ≤ r`. -/

