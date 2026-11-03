/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Localization
import StacksCheckRecall

/-!
# Vanishing of the cotangent complex along a derived diagonal

If `A → B` is a ring map with `B = B ⊗[A]^L B` in `D(B)`, then `L_{B/A}`
vanishes in `D(B)`.
-/

@[expose] public section

universe u

/- Lemma 92.8.2. Let `A → B` be a ring map such that `B = B ⊗[A]^L B`.
Then `L_{B/A} = 0` in `D(B)`, as vanishing of `derived A B`. -/

/- Under the derived-tensor identity `B = B ⊗[A]^L B`, every homology module of
`Algebra.cotangentComplex A B` vanishes. -/

