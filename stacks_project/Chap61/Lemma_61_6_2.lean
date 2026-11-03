/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski.ConnectedComponents
import StacksCheckRecall

/-!
# Lemma 61.6.2

An ind-Zariski algebra realizing a prescribed profinite map into the
connected-components quotient of a spectrum.
-/

@[expose] public section

universe u v

open PrimeSpectrum

/- Lemma 61.6.2: `hcomm` descends to compatibility over
`ConnectedComponents (PrimeSpectrum A)`, and the homeomorphism induced by `p`
transports the pullback square to the component square. -/

