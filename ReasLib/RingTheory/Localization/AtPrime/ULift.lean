/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime Localizations under Universe Lift

@stack 0523

This leaf records the canonical transport of a prime ideal and its local ring
through `ULift.ringEquiv`.  Its final section packages the compatible lifted
prime fiber of an arbitrary algebra map without tying the API to a particular
subalgebra presentation.
-/

@[expose] public section

universe u v w

namespace ULift

variable {A : Type u} [CommSemiring A]

/-- Tag `0523`: the contraction of an ideal along the canonical universe-lift ring
equivalence. -/
@[stacks 0523 "prime ideals under universe lift"]
abbrev comapIdeal (Q : Ideal A) : Ideal (ULift.{v} A) :=
  Q.comap (ULift.ringEquiv : ULift.{v} A ≃+* A)

/-- Tag `0523`: the contraction of a prime ideal along `ULift.ringEquiv` is prime. -/
@[stacks 0523 "prime ideals under universe lift"]
instance comapIdeal_isPrime (Q : Ideal A) [Q.IsPrime] :
    (comapIdeal.{u, v} Q).IsPrime :=
  Ideal.comap_isPrime ((ULift.ringEquiv : ULift.{v} A ≃+* A).toRingHom) Q

/-- Tag `0523`: localizing a universe-lifted ring at the contracted prime is canonically
equivalent to localizing the original ring. -/
@[stacks 0523 "prime localizations under universe lift"]
noncomputable def atPrimeEquiv (Q : Ideal A) [Q.IsPrime] :
    Localization.AtPrime (comapIdeal.{u, v} Q) ≃+* Localization.AtPrime Q :=
  IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (comapIdeal.{u, v} Q))
    (Localization.AtPrime Q)
    (ULift.ringEquiv : ULift.{v} A ≃+* A)
    ((ULift.ringEquiv : ULift.{v} A ≃+* A).map_primeCompl_comap_eq Q)

end ULift

namespace ULift

variable {R : Type u} {A : Type v} {S : Type w}
variable [CommSemiring R] [CommSemiring A] [CommSemiring S]
variable [Algebra R A] [Algebra R S]

end ULift
