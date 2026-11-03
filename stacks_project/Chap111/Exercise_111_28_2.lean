/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.DimensionOne
import StacksCheckRecall

@[expose] public section

universe u

open IsLocalRing

/- Exercise 111.28.2: in a one-dimensional Noetherian local ring, a nonzerodivisor
in the maximal ideal gives a principal quotient of Krull dimension zero, hence an
Artinian quotient and a singleton system of parameters, and the ring has no embedded
prime. Conversely, absence of embedded primes implies existence of a nonzerodivisor
in the maximal ideal. -/

