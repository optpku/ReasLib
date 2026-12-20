/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Int.PrimeDirectSum
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Flatness of the fraction field of the integers localized at two

This module names the localization of `ℤ` at the prime ideal `(2)` as
`Int.localizationAtTwo` and registers the flatness of its fraction field over it.
The instance follows from flatness of localization at the nonzero divisors.
-/

@[expose] public section

noncomputable section

namespace Int

/-- The localization of `ℤ` at the prime ideal `(2)`. -/
abbrev localizationAtTwo : Type :=
  PrimeDirectSum.atPrime ⟨2, Nat.prime_two⟩

/-- The fraction ring of the localization of `ℤ` at `(2)` is flat over that localization. -/
instance fractionRing_flat :
    Module.Flat localizationAtTwo (FractionRing localizationAtTwo) :=
  IsLocalization.flat _ (nonZeroDivisors _)

end Int
