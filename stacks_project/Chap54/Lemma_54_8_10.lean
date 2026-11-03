/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Normal.ReductionPossible
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 54.8.10: let `p` be prime and let `A` be a complete regular local ring of
dimension two and characteristic `p`. If `L` is an inseparable extension of degree `p`
of a fraction field `K` of `A`, then reduction to rational singularities is possible for
the integral closure of `A` in `L`. -/

