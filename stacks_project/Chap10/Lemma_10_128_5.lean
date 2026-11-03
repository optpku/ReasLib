/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Fiber.Regular
import StacksCheckRecall

/-!
# Regular Elements on the Closed Fiber

@stack 046Z
-/

@[expose] public section

/- Lemma 10.128.5: for a flat, essentially finitely presented local map `R → S`,
an element regular on
`S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R)` is regular in `S`, and its
principal quotient is flat over `R`. -/

-- The reusable owner is stated on the canonical fiber and exposes both conclusions separately.

