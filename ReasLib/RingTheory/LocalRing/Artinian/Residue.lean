/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finiteness detected on the residue field of an Artinian local ring

For a ring homomorphism with Artinian local target, finite, finite-type, and
essentially-finite-type behavior can all be detected after composing with the
residue map.  These are map-level criteria, so their canonical owner is the
`RingHom` namespace rather than a chosen composition series of the target.
-/

@[expose] public section

universe u v

open IsLocalRing

namespace RingHom

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsArtinianRing S] [IsLocalRing S]

end RingHom
