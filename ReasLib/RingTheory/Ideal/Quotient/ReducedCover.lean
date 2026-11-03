/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Ideal quotients from a reduced spectral cover

Two ideals whose zero loci cover the prime spectrum of a reduced ring have zero intersection.
Consequently, quotienting by either ideal is injective on the other ideal.
-/

@[expose] public section

universe u

namespace Ideal

variable {A : Type u} [CommRing A] [IsReduced A]

end Ideal

namespace Algebra

variable {A : Type u} [CommRing A]

end Algebra
