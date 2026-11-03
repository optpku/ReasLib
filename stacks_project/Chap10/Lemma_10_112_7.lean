/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.GoingDown
import StacksCheckRecall

/-!
# Going-Down Local Dimension Formula

@stack 00ON
-/

@[expose] public section

/- Lemma 10.112.7 (Stacks tag `00ON`): for primes `q` over `p` in a
Noetherian going-down map, `dim S_q = dim R_p + dim (S_q / pS_q)`. -/

/- Canonical pointwise and local-fiber presentations of the same formula. -/

