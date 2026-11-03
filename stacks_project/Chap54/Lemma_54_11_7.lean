/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.NormalizedSequence.Completion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

universe u

/- Lemma 54.11.7: every finite sequence of normalized blowups over the completion of a
Noetherian local domain with normal completion descends to a sequence of proper normalized
blowups, and every transition of the original sequence is recovered by base change. -/

