/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Flatness.LocalCriterion.ClosedFiber.QuotSMulTop

universe u v w

/- Theorem 41.9.2: let `A → B` be a local homomorphism of Noetherian local rings.
If the finite `B`-module `M` is flat over `A`, and multiplication by
`t ∈ IsLocalRing.maximalIdeal B` is injective on
`M ⧸ IsLocalRing.maximalIdeal A • ⊤`, then `M / tM` is flat over `A`. -/

