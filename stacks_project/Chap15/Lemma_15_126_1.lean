/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.DimensionOne.OrderOfVanishing
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.126.1

@stack 0BWS

The chapter entry recalls the exact one-dimensional local-ring statements.
The reusable power inequality and Mathlib's nonzerodivisor equality remain
available from the underlying order-of-vanishing leaf.
-/

/- Lemma 15.126.1 (1): the principal-power quotient length is bounded by its linear growth. -/

/- Lemma 15.126.1 (2): for a nonzerodivisor, the principal-power quotient length is linear. -/

#check @Ring.ord_pow
