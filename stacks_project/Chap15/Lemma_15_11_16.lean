/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.ZeroLocus.Connected
import StacksCheckRecall

/-!
# Lemma 15.11.16

@stack 09Y6
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable {A : Type u} [CommRing A]
variable (I : Ideal A) [HenselianRing A I] (p : PrimeSpectrum A)

-- Lemma 15.11.16 (09Y6): for a henselian pair `(A, I)` and a prime `p`, the closed
-- subset `V(p + I)` of `PrimeSpectrum A` is connected.

end PrimeSpectrum
