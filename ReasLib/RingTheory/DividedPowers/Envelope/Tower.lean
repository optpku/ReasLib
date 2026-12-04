/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import Mathlib.CategoryTheory.EqToHom

/-!
# Imports for towers of divided-power envelope quotients

This module re-exports the construction of the `p`-adic completion of a
divided-power envelope with a specified divided-power structure. It also makes
available the finite quotients of the envelope and its completion by powers of
`p`, with induced divided powers under the corresponding stability hypotheses,
and the categorical maps associated to equalities of objects.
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

section EnvelopeStageTower

variable (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)

variable (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
variable (hstablePow : IsStableUnderPowers E.D.dividedPowers
  (Ideal.span {(p : E.D)}) N)

variable (γhat : DividedPowers (RingHom.ker
  (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
variable (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
  (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))

end EnvelopeStageTower

end DividedPowers.PAdic
