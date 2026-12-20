/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Equiv

@[expose] public section

/-!
# Maximal-ideal quotient powers under local ring equivalences

This leaf specializes mathlib's `Ideal.quotientEquiv` to the powers of the
maximal ideals of local rings.  It is independent of completions, so the
same finite-stage equivalences are available to any inverse-system argument.
-/

open IsLocalRing

namespace RingEquiv.MaximalIdeal

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]

/-- The canonical equivalence between the quotients by corresponding maximal-ideal powers
of equivalent local rings. -/
@[stacks 0CAR "maximal-ideal quotient powers under a ring equivalence"]
def quotientPowEquiv (e : A ≃+* B) (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  Ideal.quotientEquiv (maximalIdeal A ^ n) (maximalIdeal B ^ n) e
    ((Ideal.map_pow e.toRingHom (maximalIdeal A) n).trans
      (congrArg (fun I : Ideal B => I ^ n)
        (IsLocalRing.map_ringEquiv_maximalIdeal e))).symm

end RingEquiv.MaximalIdeal
