/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.RingTheory.Topology.Adic.Taut
public import ReasLib.Topology.Algebra.Ring.Taut

/-!
# Tautness of adic homomorphisms

A continuous adic homomorphism of pre-adic rings is taut.
-/

@[expose] public section

universe u v

namespace RingHom

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [TopologicalRing.IsPreadicRing A]
variable [CommRing B] [TopologicalSpace B] [TopologicalRing.IsPreadicRing B]

end

end RingHom
