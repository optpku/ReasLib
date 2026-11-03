/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.LocallyFree.Descent
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct

universe u v w

/- Remark 35.7.8 (1): local freeness of modules does not descend along arbitrary
faithfully flat ring maps, even for projective modules that are countable direct sums
of finite locally free modules of rank one and become free after base change. -/

-- Whether the analogous implication holds for arbitrary faithfully flat maps of finite
-- presentation remains open; the next theorem records the known Noetherian case.

/- Remark 35.7.8 (2): over a Noetherian ring, an `A`-module that becomes free after a
faithfully flat base change of finite presentation is locally free. -/

