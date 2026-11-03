/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Finite
import StacksCheckRecall

@[expose] public section

/-!
@stack 031B
# Lemma 10.96.11

The finite-module completeness API is owned by
`ReasLib.RingTheory.AdicCompletion.Finite`, including the source-faithful
complete-ring specialization.
-/

/- Lemma 10.96.11: if `R` is `I`-adically complete, `M` is a finite
`R`-module, and the adic intersection is zero, then `M` is complete. -/

/- Weaker ring-side precompleteness companion. -/

