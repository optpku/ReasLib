/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.TwoPeriodic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory

universe u

/- Lemma 42.69.2: If a coherent two-periodic complex has support of relative
`δ`-dimension at most `k + 1`, and each of its two homology sheaves has support of
relative `δ`-dimension at most `k`, then their degree-`k` associated cycles are
rationally equivalent. -/

