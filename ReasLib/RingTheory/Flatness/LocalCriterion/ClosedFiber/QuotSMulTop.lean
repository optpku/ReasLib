/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.QuotSMulTop
public import ReasLib.RingTheory.Flatness.LocalCriterion.ClosedFiber.Cokernel
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal quotients and flat cokernels

This module re-exports the identification of `M / IM` with base change to `R / I`,
as well as results on iterated ideal quotients. It also re-exports the local criterion
that upgrades injectivity on the closed fiber to universal injectivity and flatness
of the cokernel under the local finiteness hypotheses.
-/

@[expose] public section

universe u v w

namespace Module.Flat

end Module.Flat
