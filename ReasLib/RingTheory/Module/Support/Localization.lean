/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.RingTheory.Module.Support.BaseChange

/-!
# Support of a localized module

This leaf records the prime-by-prime support formula for localization.  It is
independent of Cohen--Macaulay or associated-prime arguments and is therefore
the shared owner for all such applications.
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module
