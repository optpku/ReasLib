/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Localization.PrimeAvoidance

@[expose] public section

universe u

#check (PrimeSpectrum.Avoidance.submonoid :
  ∀ {A : Type u} [CommRing A], Finset (PrimeSpectrum A) → Submonoid A)

/- Lemma 33.37.12: localizing a ring away from a finite family of prime ideals gives a
semilocal ring whose maximal ideals correspond to the inclusion-maximal members of the family. -/

