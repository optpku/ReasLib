/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.ZeroLocusCover
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 38.25.11: Let `A` be a local ring and let `I, J ⊆ A` be ideals, with
`I ≠ ⊤`. If `J` is finitely generated and `I ≤ J ^ n` for every `n ≥ 1`, then
`V(I)` contains the closed points of `PrimeSpectrum A \ V(J)`. -/

