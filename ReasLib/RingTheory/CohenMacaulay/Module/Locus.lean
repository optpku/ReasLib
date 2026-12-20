/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Support
public import ReasLib.RingTheory.CohenMacaulay.Module

/-!
# The Cohen-Macaulay locus of a module

For a module over a Noetherian ring, `Module.cohenMacaulayLocus` is the set of
primes at which the localized module is zero or is Cohen-Macaulay over the
localized ring. In particular, the locus contains every prime outside the
support of the module.
-/

@[expose] public section

universe u v

namespace Module

variable (A : Type u) [CommRing A] [IsNoetherianRing A]
variable (M : Type v) [AddCommGroup M] [Module A M]

/-- The locus where the localization of `M` is zero or is Cohen-Macaulay over the
corresponding local ring. -/
def cohenMacaulayLocus : Set (PrimeSpectrum A) :=
  {p |
    Subsingleton (LocalizedModule.AtPrime p.asIdeal M) ∨
      Module.CohenMacaulay (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal M)}

end Module
