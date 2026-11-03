/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.RingTheory.KrullDimension.HeightOne
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 58.21.1: Let `A` be a Noetherian local ring with positive Krull dimension.
For `f` in its maximal ideal, there is `p ∈ V(f)` such that the localization of `A` at
`p` has Krull dimension one. -/

