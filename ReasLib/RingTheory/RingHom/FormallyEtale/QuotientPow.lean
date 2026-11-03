/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Formally étale maps and powers of quotient ideals

This leaf owns the map-first quotient statement.  The source ideal is
`J.comap f`; the compatibility proof is generated canonically by
`Ideal.le_comap_pow`, so callers do not need a separately named comap-power
object.
@stack 0H1D
-/

universe u v

namespace RingHom.FormallyEtale

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.FormallyEtale
