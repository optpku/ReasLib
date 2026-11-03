/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Kaehler.NoetherDifferent.Prod

@[expose] public section

open scoped TensorProduct

universe u v w

/- Lemma 49.6.1 (1): under the canonical four-factor decomposition of
`(B₁ × B₂) ⊗[A] (B₁ × B₂)`, the annihilator of the kernel of multiplication is
the product of the corresponding annihilators on the diagonal factors and the
zero ideals on the two cross factors. -/

/- Lemma 49.6.1 (2): the Noether different of `B₁ × B₂` over `A` is the
product of the Noether differents of `B₁` and `B₂` over `A`. -/

