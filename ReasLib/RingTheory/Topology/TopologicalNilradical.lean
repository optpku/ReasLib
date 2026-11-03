/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-!
# Closedness, radicality, and functoriality of the topological nilradical

In a linearly topologized ring the topological nilradical is a closed radical
ideal. Continuous ring homomorphisms send it into the topological nilradical of
the target, and the closure of an extended image ideal of topologically
nilpotent elements remains contained in the topological nilradical.
-/

@[expose] public section

universe u v w

namespace topologicalNilradical

section

variable {R : Type u}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]

end

section

variable {A : Type u} {B : Type v}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]

end

end topologicalNilradical
