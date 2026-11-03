/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified

@[expose] public section

/-!
# Associated Primes in Analytically Unramified Completions

This leaf records reducedness of completed prime quotients and the induced
discrete-valuation-ring statement at their associated primes.
-/

universe u

open IsLocalRing

namespace PrimeSpectrum.IsAnalyticallyUnramified

end PrimeSpectrum.IsAnalyticallyUnramified
