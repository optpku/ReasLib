/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Empty
import StacksCheckRecall

/-!
# Lemma 10.63.7
@stack 0587
-/

@[expose] public section

/- Lemma 10.63.7 (Tag 0587): over a Noetherian ring, a module is zero exactly when its set of
exact-annihilator associated primes is empty.  The owner uses the canonical set-first orientation;
its symmetry is the source's displayed orientation. -/

/- The more general Mathlib-facing `CommSemiring` owner and the two exact directional APIs. -/

