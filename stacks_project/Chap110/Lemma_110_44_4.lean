/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.Excellent
import StacksCheckRecall

@[expose] public section

universe u

open IsLocalRing
open FieldExtension.Frobenius

/- Lemma 110.44.4: a regular local ring `(A, m, κ)` of characteristic `p > 0` with
`[κ : κ ^ p] < ∞` is excellent if and only if the canonical map
`A → AdicCompletion (maximalIdeal A) A` is formally étale. -/

