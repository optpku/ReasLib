/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.AdicCompletion.UniversallyInjective

open scoped TensorProduct

universe u v w z

/- Lemma 38.8.3: if every associated prime of `N ⊗[R] Q`, for every finite
`R`-module `Q`, avoids the extension of `I` to `S`, then the canonical map from `N`
to its `I`-adic completion is universally injective over `R`. Here `N ⊗[R] Q` is
the canonical left-action presentation of the source's `Q ⊗[R] N`. -/

