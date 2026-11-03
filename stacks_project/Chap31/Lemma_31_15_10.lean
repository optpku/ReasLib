/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Principality
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 31.15.10: Let `R` be a Noetherian unique factorization domain and let `I ⊆ R` be an
ideal. If `R ⧸ I` has no embedded primes and every minimal prime over `I` has height one, then
`I` is principal. -/

