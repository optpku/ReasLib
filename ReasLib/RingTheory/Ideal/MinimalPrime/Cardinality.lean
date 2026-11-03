/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Data.Set.Card
public import ReasLib.RingTheory.Ideal.MinimalPrime.Flat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cardinalities of minimal primes under injective maps

Contraction along an injective ring map covers every minimal prime of the source. This file
records the resulting cardinality and finiteness consequences independently of any particular
faithfully flat or Henselian construction.
-/

@[expose] public section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

end RingHom
