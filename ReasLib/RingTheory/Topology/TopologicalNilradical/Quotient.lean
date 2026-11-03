/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Topology.TopologicalNilradical

/-!
# Maps on quotients by topological nilradicals

Continuous ring homomorphisms of linearly topologized rings induce
homomorphisms on their quotients by the topological nilradicals.
-/

@[expose] public section

noncomputable section

universe u v

namespace topologicalNilradical

variable {A : Type u} {B : Type v}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]

end topologicalNilradical
