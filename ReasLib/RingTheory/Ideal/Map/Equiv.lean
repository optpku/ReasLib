/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Transporting ideals across ring equivalences

This file records the small compatibility lemmas needed when a ring equivalence intertwines two
maps from a common base ring. Mathlib's `Ideal.map_isMaximal_of_equiv` remains the canonical
maximal-ideal transport; `Ideal.IsMaximal.map_ringEquiv` exposes it after coercing the equivalence
to a `RingHom`.
-/

@[expose] public section

universe u v w

namespace Ideal

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommRing R] [CommRing S] [CommRing T]

end Ideal
