/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maximal ideals under specializing spectrum maps

The closed-point consequence of a specializing map on prime spectra is naturally a statement
about an explicit ring homomorphism. The algebra-map formulation used by the chapter is a thin
specialization of this owner.
-/

@[expose] public section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom
