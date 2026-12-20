/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import ReasLib.RingTheory.KrullDimension.HeightOne
public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing.Factorization

@[expose] public section

/-!
# Orders of integral tame symbols at height-one primes

This module localizes integral nonzerodivisors at height-one primes and records the
order of the resulting integral tame symbol in the fraction field of the prime quotient.
-/

noncomputable section

open scoped BigOperators nonZeroDivisors

universe u

namespace TameSymbol.Total

/-- The localization map sends a nonzerodivisor to a nonzerodivisor at a height-one
prime. -/
def mapNonzeroAt {A : Type u} [CommRing A] (p : PrimeSpectrum.HeightOne A) :
    A⁰ →* (Localization.AtPrime p.asIdeal)⁰ :=
  ((algebraMap A (Localization.AtPrime p.asIdeal)).toMonoidHom.domRestrict A⁰).codRestrict
    (Localization.AtPrime p.asIdeal)⁰ fun a ↦
      IsLocalization.nonZeroDivisors_le_comap p.asIdeal.primeCompl
        (Localization.AtPrime p.asIdeal) a.property

end TameSymbol.Total
