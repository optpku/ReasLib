/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quotients of ring homomorphisms

This file owns the map induced on quotients by extending an ideal from the
source.  It is map-first and does not require an ambient `Algebra` instance.
-/

universe u v

namespace RingHom

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- The ring homomorphism induced by `f` after quotienting by a source ideal
and its image in the target. -/
def quotientByIdeal (f : R →+* A) (I : Ideal R) :
    R ⧸ I →+* A ⧸ I.map f :=
  Ideal.quotientMap (I.map f) f Ideal.le_comap_map

/-- The homomorphism induced by `f` on quotients by compatible source and
target ideals. Compatibility is stated map-first as `I.map f ≤ J`. -/
def quotientByIdeals (f : R →+* A) (I : Ideal R) (J : Ideal A)
    (hIJ : I.map f ≤ J) : R ⧸ I →+* A ⧸ J :=
  Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hIJ)

end RingHom
