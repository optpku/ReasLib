/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Order.Filter.CountablyGenerated
public import ReasLib.Topology.Algebra.Ring.Taut
public import ReasLib.Topology.Algebra.Ring.FaithfullyFlatOpenQuotients

/-!
# Countability descent along homomorphisms with faithfully flat open quotients

A countable fundamental system of open ideals descends along a continuous taut
homomorphism of linearly topologized rings with faithfully flat open quotients.
-/

@[expose] public section

universe u v

open scoped Topology

namespace RingHom.FaithfullyFlatOpenQuotients

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]

end RingHom.FaithfullyFlatOpenQuotients
