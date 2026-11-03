/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.Spectrum.Prime.Irreducible
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Rings with a unique minimal prime

This file collects the canonical ring-theoretic forms of the condition that a prime spectrum has
one generic point. The quotient by the nilradical is used directly, so this API is independent of
any chapter-specific name for the reduction.
-/

@[expose] public section

universe u

namespace PrimeSpectrum.UniqueMinimalPrime

variable {R : Type u} [CommRing R]

end PrimeSpectrum.UniqueMinimalPrime

namespace PrimeSpectrum.UniqueMinimalPrime

variable {R : Type u} [CommSemiring R]

end PrimeSpectrum.UniqueMinimalPrime
