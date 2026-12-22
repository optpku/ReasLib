/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Flat.Localization.AtPrime
public import ReasLib.RingTheory.Ideal.Quotient.Prime
public import ReasLib.RingTheory.Localization.AtPrime.Relative
public import ReasLib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Closed fibers of localized quotient modules

This leaf transports flatness of `M / ISM` over `R / I` to the corresponding
quotient of `M_q`.  It keeps the quotient-prime localization and the relative
prime-localization scalar actions local to the proof.

@stack 0523
-/

@[expose] public section

universe u v w

open scoped Pointwise

namespace Module.Flat

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

omit [Module R M] [IsScalarTower R S M] in
private lemma localizedMappedIdeal_smulTop_eq
    (I : Ideal R) (q : PrimeSpectrum S) :
    let Sq := Localization.AtPrime q.asIdeal
    let Mq := LocalizedModule.AtPrime q.asIdeal M
    let IS := Ideal.map (algebraMap R S) I
    let K := Ideal.map (algebraMap S Sq) IS
    (IS • (⊤ : Submodule S M)).localized q.asIdeal.primeCompl =
      K • (⊤ : Submodule Sq Mq) := by
  intro Sq Mq IS K
  rw [Submodule.localized, Submodule.localized'_smul, Ideal.localized'_eq_map,
    Submodule.localized'_top]

private noncomputable def localizedMappedIdealQuotientEquiv
    (I : Ideal R) (q : PrimeSpectrum S) :
    let Sq := Localization.AtPrime q.asIdeal
    let Mq := LocalizedModule.AtPrime q.asIdeal M
    let IS := Ideal.map (algebraMap R S) I
    let K := Ideal.map (algebraMap S Sq) IS
    LocalizedModule.AtPrime q.asIdeal
        (M ⧸ (IS • (⊤ : Submodule S M))) ≃ₗ[Sq]
      Mq ⧸ (K • (⊤ : Submodule Sq Mq)) :=
  let IS := Ideal.map (algebraMap R S) I
  (localizedQuotientEquiv q.asIdeal.primeCompl
      (IS • (⊤ : Submodule S M))).symm.trans
    (Submodule.quotEquivOfEq _ _
      (localizedMappedIdeal_smulTop_eq (R := R) (S := S) (M := M) I q))

private noncomputable def closedFiberMap
    (I : Ideal R) (q : PrimeSpectrum S) :
    let Sq := Localization.AtPrime q.asIdeal
    let Mq := LocalizedModule.AtPrime q.asIdeal M
    let IS := Ideal.map (algebraMap R S) I
    let Bbar := S ⧸ IS
    let Qbar := M ⧸ (IS • (⊤ : Submodule S M))
    let K := Ideal.map (algebraMap S Sq) IS
    let Tgt := Mq ⧸ (K • (⊤ : Submodule Sq Mq))
    Qbar →ₗ[Bbar] Tgt := by
  intro Sq Mq IS Bbar Qbar K Tgt
  let e : LocalizedModule.AtPrime q.asIdeal Qbar ≃ₗ[Sq] Tgt :=
    localizedMappedIdealQuotientEquiv (R := R) (S := S) (M := M) I q
  let f : Qbar →ₗ[S] Tgt :=
    (e.restrictScalars S).toLinearMap.comp
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl Qbar)
  exact LinearMap.extendScalarsOfSurjective
    (R := S) (S := Bbar) Ideal.Quotient.mk_surjective f

private lemma localizedSourceIdeal_map_eq
    (I : Ideal R) (q : PrimeSpectrum S) :
    let p := q.asIdeal.under R
    let Rp := Localization.AtPrime p
    let Sq := Localization.AtPrime q.asIdeal
    let J := Ideal.map (algebraMap R Rp) I
    let IS := Ideal.map (algebraMap R S) I
    let K := Ideal.map (algebraMap S Sq) IS
    letI : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
    Ideal.map (algebraMap Rp Sq) J = K := by
  intro p Rp Sq J IS K
  letI : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  calc
    Ideal.map (algebraMap Rp Sq) J = Ideal.map (algebraMap R Sq) I := by
      dsimp [J]
      rw [Ideal.map_map]
      exact congrArg (fun f : R →+* Sq ↦ Ideal.map f I)
        (IsScalarTower.algebraMap_eq R Rp Sq).symm
    _ = K := by
      dsimp [K, IS]
      rw [Ideal.map_map]
      exact congrArg (fun f : R →+* Sq ↦ Ideal.map f I)
        (IsScalarTower.algebraMap_eq R S Sq)

end Module.Flat
