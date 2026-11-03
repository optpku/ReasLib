/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Ideal.HilbertSamuel.PrimeDecomposition

open scoped BigOperators

universe u v

/- Lemma 43.15.3: the degree-`d` Hilbert--Samuel multiplicity of a finite module over a
Noetherian local ring is the if-restricted finsum over primes `p` with
`ringKrullDim (R ⧸ p.asIdeal) = d`, weighted by the length of the localized module. -/

