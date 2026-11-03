/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Resolution.Quotient

@[expose] public section

universe u v w

/- Lemma 16.9.2: resolution lifts through the quotient by eighth powers of a
finite base family under the successive-annihilator and strict-standardness
hypotheses. -/

#check @Ideal.finPowerSpan
#check @Ideal.finPrefixPowerSpan
#check @Ideal.map_finPrefixPowerSpan
#check @RingTheory.Sequence.PrefixPowerQuotient
#check @RingTheory.Sequence.prefixQuotientClass
#check @RingTheory.Sequence.StableAnnihilator
#check @RingTheory.Sequence.StableAnnihilators
#check @PrimeSpectrum.PowerSpan.quotient
