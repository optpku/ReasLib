/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.LocalProperties.Semilocal
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Localization away from finitely many prime ideals

This leaf packages the multiplicative submonoid obtained by avoiding every
member of a finite family of prime ideals, along with the resulting semilocal
localization and its maximal-ideal correspondence.
-/

@[expose] public section

universe u

namespace PrimeSpectrum.Avoidance

variable {A : Type u} [CommRing A]

/-- The multiplicative submonoid of elements avoiding every prime in `s`. -/
def submonoid (s : Finset (PrimeSpectrum A)) : Submonoid A :=
  ⨅ p : s, p.1.asIdeal.primeCompl

end PrimeSpectrum.Avoidance
