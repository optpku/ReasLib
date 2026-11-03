/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Regularity.Counterexample
import StacksCheckRecall

@[expose] public section

universe u

open IsLocalRing

namespace RingTheory.Sequence

/- Lemma 110.15.2: there exists a local homomorphism of local rings `algebraMap A B` and a
regular sequence `x`, `y` in `maximalIdeal B` such that `B ⧸ Ideal.ofList [x, y]` is flat over
`A`, but the images of `x`, `y` in `B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A)` form
neither a regular sequence nor a Koszul-regular sequence. -/

end RingTheory.Sequence
