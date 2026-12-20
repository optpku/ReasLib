/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Away.Ideal
public import ReasLib.RingTheory.Localization.Away.Relative
public import ReasLib.RingTheory.QuasiFinite.FiniteType

@[expose] public section

/-!
# Quasi-finiteness at localized primes

This leaf records the primewise invariance of `Algebra.QuasiFiniteAt` under a
target localization when the localized prime contracts to the original one.

The product-localization API for Stacks tag `077H` lives here as a thin
quasi-finiteness layer over the generic ideal and relative-localization owners.

@stack 077H
@stack 0C6H
-/

universe u v w

namespace Algebra.QuasiFiniteAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A bijective standard local-ring map `Rₚ → S_q` makes the target localization
quasi-finite over `R`. -/
@[stacks 00QR "quasi-finite local isomorphism"]
theorem of_bijective_localRingHom
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hq : q.LiesOver p)
    (hlocal :
      Function.Bijective (Localization.localRingHom p q (algebraMap R S) hq.over)) :
    Algebra.QuasiFiniteAt R q := by
  -- Local instance justification (proof-local temporary data): the algebra action is induced by
  -- the explicit local-ring map whose bijectivity is assumed in `hlocal`.
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q (algebraMap R S) hq.over).toAlgebra
  have hlocal' :
      Function.Bijective
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    simpa [RingHom.algebraMap_toAlgebra] using hlocal
  let e : Localization.AtPrime p ≃ₐ[Localization.AtPrime p] Localization.AtPrime q :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) hlocal'
  let eR : Localization.AtPrime q ≃ₐ[R] Localization.AtPrime p := e.symm.restrictScalars R
  exact (Algebra.QuasiFinite.iff_of_algEquiv (R := R) eR).mpr inferInstance

section Tower

variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]

end Tower

section AwayProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

end AwayProduct

end Algebra.QuasiFiniteAt

namespace Algebra.FiniteType.QuasiFiniteAt

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

end Algebra.FiniteType.QuasiFiniteAt

namespace Algebra.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.QuasiFinite
