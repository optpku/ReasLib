/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.Openness
import StacksCheckRecall

@[expose] public section

open scoped ENat

universe u v

/- Lemma 51.9.2: If a finite module over a Noetherian ring has finite depth
`e` at a prime `p`, then some nonempty relatively open subset of `V(p)` has
depth at least `e` everywhere, with depth equal to `e` at only finitely many
points. -/

