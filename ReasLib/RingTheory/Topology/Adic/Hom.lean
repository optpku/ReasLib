/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Topology.Adic.Basic

/-!
# Adic homomorphisms of pre-adic rings

A ring homomorphism of pre-adic rings is adic when some ideal of definition of the source
induces the ambient topology on the target.
-/

@[expose] public section

universe u v w

namespace RingHom

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A]
variable [CommRing B] [TopologicalSpace B]

/-- A homomorphism of pre-adic rings is adic if some ideal of definition of the source
induces the ambient topology on the target. -/
def IsAdicHom [TopologicalRing.IsPreadicRing A] [TopologicalRing.IsPreadicRing B]
    (φ : A →+* B) : Prop :=
  ∃ I : Ideal A, TopologicalRing.Ideal.IsIdealOfDefinition I ∧ IsAdic (Ideal.map φ I)

variable [TopologicalRing.IsPreadicRing A] [TopologicalRing.IsPreadicRing B]

namespace IsAdicHom

end IsAdicHom

variable {C : Type w}
variable [CommRing C] [TopologicalSpace C] [TopologicalRing.IsPreadicRing C]

namespace IsAdicHom

end IsAdicHom

end RingHom
