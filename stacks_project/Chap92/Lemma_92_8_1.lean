/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Localization
import StacksCheckRecall

/-!
# Localization of the cotangent complex at the bottom

If `A → A' → B` are ring maps with `B = B ⊗[A]^L A'` in `D(A')`, then the
canonical comparison `toRelativeMap : L_{B/A} ⟶ L_{B/A'}` is an isomorphism
in `D(B)`.
-/

@[expose] public section

universe u

/- Lemma 92.8.1. Let `A → A' → B` be ring maps such that `B = B ⊗[A]^L A'`.
Then `L_{B/A} = L_{B/A'}` in `D(B)`, via the canonical comparison. -/

