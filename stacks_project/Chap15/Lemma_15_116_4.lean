/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution.Composition
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.116.4

The four ascent and descent clauses are source-facing recalls of the reusable composition API.
The quotient-field normalization in clauses (3) and (4) is owned by
`DVR.BaseChange.IsWeakSolutionOnFactor` and `DVR.BaseChange.IsSolutionOnFactor`.

@stack 09ES
-/

