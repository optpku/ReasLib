/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Height

@[expose] public section

/-!
# Ideals at Prime Localizations

This leaf names the ideal and quotient obtained after localizing an ambient ring at a prime.
-/

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The extension of an ideal to the localization of its ambient ring at a prime. -/
abbrev localizationAtPrime (I : Ideal R) (p : PrimeSpectrum R) :
    Ideal (Localization.AtPrime p.asIdeal) :=
  I.map (algebraMap R (Localization.AtPrime p.asIdeal))

/-- The quotient of a prime localization by the extension of an ambient ideal. -/
abbrev quotientAtPrime (I : Ideal R) (p : PrimeSpectrum R) : Type u :=
  Localization.AtPrime p.asIdeal ⧸ I.localizationAtPrime p

end Ideal

