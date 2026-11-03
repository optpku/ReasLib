/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module.RegularSequence.GoodElement
import StacksCheckRecall

/-!
# Good elements for Cohen--Macaulay modules

The source condition is phrased through the equivalent prefix-quotient
description of the relevant support intersections.

@stack 00N4
-/

/- Lemma 10.103.2 (1): a good element is regular. -/

/- Lemma 10.103.2 (2): the quotient remains Cohen--Macaulay. -/

/- Lemma 10.103.2 (3): the shortened sequence remains maximal regular. -/

@[stacks 00N4 "good element predicate"]
#check @Module.IsGoodWithRespectTo
