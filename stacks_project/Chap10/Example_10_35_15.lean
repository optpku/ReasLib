/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import StacksCheckRecall

/-!
# Localizing `Z_(2)` away from 2

@stack 00G7

Example 10.35.15 shows why the Jacobson hypothesis cannot be omitted from Lemma 10.35.14. The
concrete localization rings and their equivalence with `Q` are retained; the intermediate
classification of the basic open is proof infrastructure.
-/

@[expose] public section

open PrimeSpectrum IsLocalRing IsFractionRing

/-- The prime ideal `(2)` of `Z`. -/
abbrev twoIdeal : Ideal ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)

#check @Localization.AtPrime
#check @Localization.Away
#check @IsFractionRing
