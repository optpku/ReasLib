/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.Gorenstein.Local

/-!
# Gorenstein rings

The class `IsGorensteinRing` requires a commutative ring to be Noetherian
and each of its prime localizations to be Gorenstein local, meaning that
the localized ring has finite injective dimension as a module over itself.
The class gives an `IsGorensteinLocalRing` instance at every prime ideal.
-/

@[expose] public section

universe u

/-- A commutative ring is Gorenstein if it is Noetherian and its localization at every
prime ideal is a Gorenstein local ring. -/
class IsGorensteinRing (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- The localization at every prime ideal is a Gorenstein local ring. -/
  isGorensteinLocalRing_localization (p : Ideal R) [p.IsPrime] :
    IsGorensteinLocalRing (Localization.AtPrime p)

namespace IsGorensteinRing

variable (R : Type u) [CommRing R]

/-- Prime localizations of a Gorenstein ring are Gorenstein local rings. -/
instance instLocalizationAtPrime [h : IsGorensteinRing R] (p : Ideal R) [p.IsPrime] :
    IsGorensteinLocalRing (Localization.AtPrime p) :=
  h.isGorensteinLocalRing_localization p

end IsGorensteinRing

