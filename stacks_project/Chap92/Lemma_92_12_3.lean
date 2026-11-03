/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.Tor
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

/- Lemma 92.12.3: For the polynomial ring `P = MvPolynomial σ A` and its variable ideal
`I = MvPolynomial.idealOfVars σ A`, the inclusions `I ^ (n + 1) ≤ I ^ n` induce zero maps
on `Tor_i^P(A, -)` for every `i` and `n`, with `A` acted on through `constantCoeff`. -/

