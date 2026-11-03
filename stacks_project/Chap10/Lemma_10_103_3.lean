/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module.Quotient
import StacksCheckRecall

/-!
# A one-step support-dimension drop

The source intersection `Module.support R M ∩ PrimeSpectrum.zeroLocus {g}`
is represented by the canonically equal support of `QuotSMulTop g M`.

@stack 00N5
-/

/- The support of the principal quotient is the source's intersection with
the singleton zero locus. -/
@[stacks 00N5 "support view"]
#check @Module.support_quotSMulTop

/- Lemma 10.103.3 (1): a one-step support-dimension drop makes the parameter
regular on a Cohen--Macaulay module. -/

/- Lemma 10.103.3 (2): the quotient remains Cohen--Macaulay. -/

/- Lemma 10.103.3 (3): quotient depth drops by one. -/

