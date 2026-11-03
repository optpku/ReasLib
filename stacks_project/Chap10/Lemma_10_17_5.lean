/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Localization.Homeomorph
import StacksCheckRecall

/-!
# Spectrum of a localization

@stack 00E3
-/

@[expose] public section

/- Lemma 10.17.5, tag `00E3`: the source-facing localization-spectrum
homeomorphism is owned by the reusable `PrimeSpectrum` API. -/
@[stacks 00E3]
#check @PrimeSpectrum.localizationHomeomorph

