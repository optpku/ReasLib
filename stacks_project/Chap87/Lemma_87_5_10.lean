/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Ring.Taut.OpenMapping
import StacksCheckRecall

/-!
# Lemma 87.5.10

A continuous taut homomorphism of linearly topologized rings with dense image,
from a complete source with a countable fundamental system of open ideals to a
separated target, is surjective and open; the target is complete and identifies
with the quotient by the kernel.
-/

@[expose] public section

universe u v

open scoped Topology

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]

/- Lemma 87.5.10: A continuous taut dense homomorphism from a complete, countably
based linearly topologized ring to a separated one is open and surjective; its
target is complete and is the quotient by its closed kernel. -/

