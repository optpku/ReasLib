/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified.Counterexample

@[expose] public section

universe u

/- Lemma 110.18.1: there exists a local Noetherian 2-dimensional domain `B`, complete
with respect to a principal ideal `I = Ideal.span {b}`, and an element `f` of the
maximal ideal not in `I`, such that the `I`-adic completion `C` of
`Localization.Away f` is nonreduced and even `C[1/b]` is nonreduced. -/

