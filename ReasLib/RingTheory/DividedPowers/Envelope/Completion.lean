/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.FiniteStage
public import ReasLib.RingTheory.DividedPowers.AdicCompletion
public import ReasLib.RingTheory.DividedPowers.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The p-adic completion of a divided-power envelope

Let `D` be the ring of a relative divided-power envelope. When a power of `(p)` is
contained in the distinguished ideal of `D`, the `p`-adic completion maps to the
quotient by that ideal. A chosen divided-power structure on the kernel makes the
completion a divided-power ring. If the canonical completion map preserves divided
powers, it composes with the envelope's base morphism to give the base morphism into
the completion.

The envelope and its completion also give divided-power rings modulo powers of `(p)`
when the intersections with their respective distinguished ideals are stable under
divided powers.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DividedPowers.PAdic
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (A P : Type u) [CommRing A] [CommRing P]
variable (I : Ideal A) (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable [Algebra A P]
variable (J : Ideal P) (hIJ : Ideal.map (algebraMap A P) I ≤ J)

/-- The divided-power ring on the principal-adic completion of an envelope. -/
def completionRing
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    DividedPowerRing :=
  DividedPowerRing.of (AdicCompletion (Ideal.span {(p : E.D)}) E.D)
    (RingHom.ker (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)) γhat

/-- The canonical map from the envelope ring to its completed divided-power ring. -/
noncomputable def completionMap
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    E.D →+* completionRing p A P I γ J hIJ E N hN γhat :=
  algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)

/-- The divided-power quotient of an envelope by the `e`th power of `(p)`. -/
def envelopeQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (e : ℕ)
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) : DividedPowerRing :=
  DividedPowerRing.of (E.D ⧸ Ideal.span {(p : E.D)} ^ e)
    (Ideal.map (Ideal.Quotient.mk (Ideal.span {(p : E.D)} ^ e)) E.D.ideal)
    (DividedPowers.Quotient.dividedPowers E.D.dividedPowers hstable)

/-- The divided-power quotient of the completed envelope by the `e`th power of `(p)`. -/
def completionQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal)) : DividedPowerRing :=
  DividedPowerRing.of
    (completionRing p A P I γ J hIJ E N hN γhat ⧸
      Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)
    ((completionRing p A P I γ J hIJ E N hN γhat).ideal.map
      (Ideal.Quotient.mk (Ideal.span
        {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)))
    (DividedPowers.Quotient.dividedPowers
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers hstableHat)

/-- Named application of the canonical completed envelope ring. -/
noncomputable abbrev envelopeCompletionRing
    (p : ℕ) [Fact (Nat.Prime p)]
    (A P : Type u) [CommRing A] [CommRing P]
    (I : Ideal A) (γ : DividedPowers I)
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (J : Ideal P)
    (hIJ : Ideal.map (algebraMap A P) I ≤ J)
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    DividedPowerRing :=
  completionRing p A P I γ J hIJ E N hN γhat

/-- The completion map into `envelopeCompletionRing`. -/
noncomputable abbrev envelopeCompletionMap
    (p : ℕ) [Fact (Nat.Prime p)]
    (A P : Type u) [CommRing A] [CommRing P]
    (I : Ideal A) (γ : DividedPowers I)
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (J : Ideal P)
    (hIJ : Ideal.map (algebraMap A P) I ≤ J)
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    E.D →+* envelopeCompletionRing p A P I γ J hIJ E N hN γhat :=
  completionMap p A P I γ J hIJ E N hN γhat

/-- The divided-power base morphism into the completed envelope. -/
noncomputable def envelopeCompletionBase
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))) :
    DividedPowers.DPMorphism γ
      (envelopeCompletionRing p A P I γ J hIJ E N hN γhat).dividedPowers :=
  DividedPowers.DPMorphism.comp (DividedPowers.DPMorphism.mk' hγhat) E.base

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
