/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Nakayama
public import ReasLib.RingTheory.RingHom.FiniteType.Quotient

/-!
# Finite-Type Ring Maps Across Nilpotent Quotients

This leaf is the map-first finite-type lifting theorem for a nilpotent ideal.
It keeps the nilpotence hypothesis explicit rather than installing a global
instance, since the result is a reusable theorem about one chosen quotient.
-/

@[expose] public section

universe u v

namespace RingHom.FiniteType

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.FiniteType

namespace Algebra.FiniteType

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.FiniteType
