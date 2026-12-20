/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.NonminimalPrimes

/-!
# Minimal points and local prime ideals

For a subset `T` of the prime spectrum, `MinimalPoints T` is the full subcategory
on the points of `T` that have no distinct generalization in `T`.
For each prime `p`, `extendedPrime p` extends `p` along the localization map
to the local ring at `p`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The extension `p A_p` of a prime ideal `p` to its local ring. -/
def extendedPrime (p : PrimeSpectrum A) : Ideal (Localization.AtPrime p.asIdeal) :=
  p.asIdeal.map (algebraMap A (Localization.AtPrime p.asIdeal))

/-- The full subcategory of primes lying in `T \ nonminimalPrimes T`. -/
abbrev MinimalPoints (T : Set (PrimeSpectrum A)) :=
  ObjectProperty.FullSubcategory (fun p : PrimeSpectrum A ↦ p ∈ T \ nonminimalPrimes T)

end CategoryTheory.ModuleCat.SupportedOn
