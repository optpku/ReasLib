/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.RegularSequence
import StacksCheckRecall

@[expose] public section

open RingTheory.Sequence
open scoped ENat

universe u v

/- Lemma 47.11.3 (1): if `x ∈ I` is a nonzerodivisor on a finite `A`-module
`M` with `IM ≠ M`, then quotienting `M` by `xM` lowers its `I`-depth by one. -/

/- Lemma 47.11.3 (2): every `M`-regular sequence in `I` extends to an
`M`-regular sequence in `I` whose length is the `I`-depth of `M`. -/

