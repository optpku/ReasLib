/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Etale.Weakly.MaximalSubalgebra

/-!
@stack 0CKS
-/

@[expose] public section

universe u v

open scoped WeaklyEtale

/- Lemma 15.106.2, tag `0CKS`: over a field, the supremum of the weakly etale subalgebras of a
commutative algebra is itself weakly etale and contains every weakly etale subalgebra. -/

#check @Subalgebra.maximalWeaklyEtale

