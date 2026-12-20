/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.OfDefinition

/-!
# Minimal-Prime Localizations

@stack 00EU
@stack 00EW
@stack 07FE

This leaf records the zero-dimensional, nilpotence, and field consequences of
localizing a commutative ring at a minimal prime.  The primary API is stated
for an arbitrary ideal equipped with `IsMinimalPrime`; the `minimalPrimes R`
namespace supplies the canonical indexed interface used by products over all
minimal primes.
-/

@[expose] public section

universe u v

namespace minimalPrimes

section

variable {R : Type u} [CommSemiring R]

/-- A bundled minimal prime carries its canonical primality instance. -/
@[stacks 00EU "minimal-prime subtype instance"]
instance instIsPrime (p : minimalPrimes R) : p.1.IsPrime :=
  p.2.isPrime

end

end minimalPrimes

namespace Ideal

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end

end Ideal

namespace IsMinimalPrime

section

variable {R : Type u} [CommSemiring R] {p : Ideal R} [p.IsPrime]

end

section

variable {R : Type u} [CommRing R] [IsReduced R] {p : Ideal R} [p.IsPrime]

end

end IsMinimalPrime

namespace minimalPrimes

section

variable {R : Type u} [CommSemiring R]

end

section

variable {R : Type u} [CommRing R] [IsReduced R]

end

section

variable {R : Type u} [CommRing R] [IsReduced R]

end

end minimalPrimes
