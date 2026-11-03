/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Fiber.IdealDepth
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.11.5: if the closed fiber of a flat local map of Noetherian local
rings is Cohen–Macaulay, then the `I`-depth of the target is bounded below by
the difference between the dimensions of `S/(𝔪S)` and `S/(𝔪S + I)`. -/

