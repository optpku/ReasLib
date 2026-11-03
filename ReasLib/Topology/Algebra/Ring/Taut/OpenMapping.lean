/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Ring.Taut
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Open mapping for taut homomorphisms of linearly topologized rings

A continuous taut homomorphism with dense image from a complete, countably based
linearly topologized ring to a separated one is open and surjective. Its target
is complete and is identified with the quotient by its closed kernel.
-/

@[expose] public section

universe u v

open scoped Topology

namespace RingHom.IsTaut

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]

end RingHom.IsTaut
