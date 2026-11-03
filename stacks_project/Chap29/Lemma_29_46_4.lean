/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Subring.Powers

universe u

/- Lemma 29.46.4: Let `A` be a subring of a commutative ring `B`. If `b ∉ A`, while `b ^ n ∈ A`
and `b ^ (n + 1) ∈ A` for some `n ≥ 2`, then some `b' ∉ A` has both `b' ^ 2 ∈ A` and
`b' ^ 3 ∈ A`. -/

