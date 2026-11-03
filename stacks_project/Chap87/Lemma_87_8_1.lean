/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Ring.FaithfullyFlatOpenQuotients.Countable
import StacksCheckRecall

/-!
# Lemma 87.8.1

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

/- Lemma 87.8.1: In the situation of a continuous taut homomorphism `φ : A →+* B`
of linearly topologized rings with `φ.FaithfullyFlatOpenQuotients`, if `B` has a
countable fundamental system of open ideals, then `A` has a countable fundamental
system of open ideals. -/

/- If `J n` is a countable fundamental system of open ideals of `B`, then there
exists a countable fundamental system of open ideals of `A`. -/

end RingHom.FaithfullyFlatOpenQuotients
