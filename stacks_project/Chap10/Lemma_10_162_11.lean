/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified.AtPrime
import StacksCheckRecall

@[expose] public section

/-!
# Associated Primes of Completed Prime Quotients

@stack 032Z

This source-facing entry recalls the reusable completed-localization criterion
for analytically unramified prime quotients.
-/

-- Lemma 10.162.11, tag `032Z`: an associated-prime localization of the
-- completed quotient of an analytically unramified prime is a discrete
-- valuation ring whenever the corresponding source localization is one.

