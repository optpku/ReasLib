/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Complete integral closures

`completeIntegralClosure R S` is Mathlib's canonical subalgebra of almost
integral elements.  This leaf exposes the bottom-subalgebra criterion and its
fraction-ring consequence without introducing a parallel ``completely normal''
predicate.
-/

universe u v

namespace CompleteIntegralClosure

/- Proof strategy: rewrite membership in `completeIntegralClosure` with
`mem_completeIntegralClosure`, then use `Algebra.mem_bot` and `Set.mem_range`. -/

/- Proof strategy: combine `integralClosure_le_completeIntegralClosure` with
`IsIntegrallyClosed.integralClosure_eq_bot_iff`. -/

end CompleteIntegralClosure
