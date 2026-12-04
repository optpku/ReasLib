/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Tower
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.RingTheory.DividedPowers.Thickening.Category
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Imports for crystalline divided-power envelopes

This module re-exports the envelope tower interface, the category of affine
divided-power thickenings, and the theory of completed crystalline objects.
A completed crystalline object is a divided-power ring over the base that is
`p`-adically complete and surjects onto the target with its divided-power ideal
as kernel. Multivariate polynomial rings are also available for presentations
over the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DividedPowers Opposite

universe u

namespace DividedPowers.PAdic

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (A P : Type u) [CommRing A] [CommRing P]
variable (I : Ideal A) (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable [Algebra A P]
variable (C : Type u) [CommRing C]
variable (f : A →+* C) (π : P →+* C)
variable (hπ_A : π.comp (algebraMap A P) = f)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (J : Ideal P) (hJ : J = RingHom.ker π)
variable (hIJ : Ideal.map (algebraMap A P) I ≤ J)

end DividedPowers.PAdic
