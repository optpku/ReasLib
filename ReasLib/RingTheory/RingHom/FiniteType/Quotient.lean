/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Quotient

/-!
# Finite-Type Ring Maps After Quotienting

This leaf records finite-type permanence for the map induced after quotienting
the source by an ideal and the target by its image.  The owner is map-first, so
it does not impose an ambient `Algebra` instance on consumers.
-/

@[expose] public section

universe u v

namespace RingHom.FiniteType

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.FiniteType
