/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.NonZeroDivisors
import StacksCheckRecall

@[expose] public section

/-!
Lemma 10.28.12: an ideal maximal among those containing no nonzerodivisor is prime. If the ring is
nonzero and every nonzero prime ideal contains a nonzerodivisor, then the ring is a domain.

The first clause is the canonical maximal-disjoint criterion specialized to `nonZeroDivisors`; the
second clause and its symmetric companion are owned by `IsDomain`.

@stack 05KI
-/

