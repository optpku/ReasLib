/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Ideal.LocallyPrincipal

@[expose] public section

universe u

/- Lemma 110.32.1: there exists a domain `A` and a nonzero ideal `I ⊆ A` such that
`I.localizationAtPrime q` is a principal ideal for every prime `q` of `A`, but `I` is
not invertible as an `A`-module. -/

