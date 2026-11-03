/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.PresentationStability
import StacksCheckRecall

/-!
@stack 00S5
-/

@[expose] public section

/- Lemma 10.134.15 [stacks 00S5]: canonical recall of stable presentation-independence for
finite conormal modules.  The reusable owner is
`Algebra.Generators.Cotangent.stableEquivFree`; the intermediate owner APIs
`complexTermStableEquiv`, `liftStableEquiv`, and `stableEquiv` retain the corresponding
chain-complex, lifted, and coordinate-free forms. -/

