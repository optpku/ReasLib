/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

universe u v w

namespace Module

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]
variable {N : Type w} [AddCommGroup N] [Module A N]

/-- The support of an element of a module, defined by the zero locus of its annihilator. -/
def elementSupport (A : Type u) [CommRing A] {M : Type v}
    [AddCommGroup M] [Module A M] (m : M) : Set (PrimeSpectrum A) :=
  PrimeSpectrum.zeroLocus ((A ∙ m : Submodule A M).annihilator)

end Module
