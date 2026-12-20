/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit
public import ReasLib.RingTheory.AdicCompletion.Quotient
public import ReasLib.RingTheory.DividedPowers.Category
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import ReasLib.RingTheory.DividedPowers.Extension
public import ReasLib.RingTheory.Localization.AtPrime.Int

@[expose] public section

/-!
# Adic completion of divided power rings

This file separates three reusable layers of the completion construction:

* divided powers respect congruence modulo powers of a principal ideal;
* stable ideal-power quotients form a canonical sequential inverse system;
* the completed divided power ring carries a canonical cone over that system.

The final results specialize these constructions to the `p`-adic setting.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DividedPowers

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Divided powers are stable under powers of `J` from stage `offset` onward when every
intersection `J ^ (e + offset) ⊓ I` is a sub-divided-power ideal. -/
@[stacks 07KD "eventual stability under ideal powers"]
def IsStableUnderPowers (γ : DividedPowers I) (J : Ideal A) (offset : ℕ) : Prop :=
  ∀ e : ℕ, IsSubDPIdeal γ (J ^ (e + offset) ⊓ I)

namespace QuotientPowerTower

variable (γ : DividedPowers I) (J : Ideal A) (offset : ℕ)
variable (hstable : γ.IsStableUnderPowers J offset)

/-- The `e`th divided power quotient after the chosen stable offset. -/
noncomputable abbrev stage (e : ℕ) : DividedPowerRing :=
  DividedPowerRing.of (A ⧸ J ^ (e + offset))
    (I.map (Ideal.Quotient.mk (J ^ (e + offset))))
    (DividedPowers.Quotient.dividedPowers γ (hstable e))

variable (hpow : J ^ offset ≤ I)
variable (γhat : DividedPowers (RingHom.ker (AdicCompletion.toQuotient J I offset hpow)))

/-- The completed divided power ring at the cone point. -/
noncomputable abbrev completion : DividedPowerRing :=
  DividedPowerRing.of (AdicCompletion J A)
    (RingHom.ker (AdicCompletion.toQuotient J I offset hpow)) γhat

end QuotientPowerTower

end DividedPowers
