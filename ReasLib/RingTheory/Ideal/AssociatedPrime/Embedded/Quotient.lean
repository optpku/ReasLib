/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded

@[expose] public section

/-!
# Removing Embedded Associated Primes

@stack 02M6

This leaf owns the canonical largest submodule with nowhere-dense support and
the embedded-prime-free quotient it determines.
-/

universe u v

open PrimeSpectrum TopologicalSpace

namespace Module

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

namespace embeddedPrimeFreeSubmodule

variable [IsNoetherianRing R] [Module.Finite R M]

end embeddedPrimeFreeSubmodule
end Module
