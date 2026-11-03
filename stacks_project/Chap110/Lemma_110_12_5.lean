/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.PowerSeries.Normal
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 110.12.5: if `R` is a domain with fraction field `K` and
`PowerSeries R` is flat over `Polynomial R`, then `R` is integrally closed
if and only if `completeIntegralClosure R K = ⊥`. -/

