/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Adic completion transport along ring equivalences

This file constructs the comparison equivalence between adic completions when
a ring equivalence identifies the defining ideals.
-/

@[expose] public section

noncomputable section

universe u v

namespace AdicCompletion

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Finite-stage comparison maps of adic completions along a ring
equivalence that identifies the defining ideals. -/
def ringCongrFamily (e : R ≃+* S) {I : Ideal R} {J : Ideal S}
    (h : I.map e.toRingHom = J) (n : ℕ) :
    AdicCompletion I R →+* S ⧸ J ^ n :=
  (Ideal.quotientEquiv (I ^ n) (J ^ n) e
      ((Ideal.map_pow e.toRingHom I n).trans (congrArg (fun K => K ^ n) h)).symm).toRingHom.comp
    (evalₐ I n).toRingHom

end AdicCompletion
