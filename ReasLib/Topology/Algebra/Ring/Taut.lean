/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Taut homomorphisms of linearly topologized rings

A continuous homomorphism of linearly topologized rings is taut when the closures of the
extensions of open ideals of the source form a fundamental system of open ideals of the target.
-/

@[expose] public section

open scoped Topology

universe u v w

namespace RingHom

/-- A homomorphism of linearly topologized rings is taut if the closures of the
extensions of open ideals of the source form a fundamental system of neighborhoods
of `0` in the target. -/
def IsTaut {A : Type u} {B : Type v}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]
    (φ : A →+* B) : Prop :=
  (nhds (0 : B)).HasBasis (fun I : Ideal A ↦ IsOpen (I : Set A))
    (fun I ↦ ((Ideal.map φ I).closure : Set B))

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]
variable {C : Type w}
variable [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLinearTopology C C]

namespace IsTaut

end IsTaut

end RingHom
