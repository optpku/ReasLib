/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FormalFiber.PRing
import StacksCheckRecall

/-!
# Lemma 15.51.1

@stack 0BIS
-/

@[expose] public section

/- Lemma 15.51.1, tag `0BIS`: a Noetherian ring is a `P`-ring exactly when every formal
fiber attached to an inclusion of primes `q ≤ p` has property `P`. -/

/- Formal fibers of the fixed localization `R_p` are indexed by primes `q ≤ p` of `R`. -/

/- Prime localization preserves the stronger `P`-ring condition. -/

/- Conversely, the `P`-ring condition can be assembled from all prime localizations. -/

