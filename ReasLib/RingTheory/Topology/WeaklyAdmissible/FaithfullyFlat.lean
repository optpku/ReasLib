/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness over weakly admissible rings

For flat algebras over a weakly admissible ring, faithful flatness can be tested
after quotienting by weak ideals of definition.
-/

@[expose] public section

universe u v

namespace TopologicalRing

variable (B : Type u) [CommRing B] [TopologicalSpace B]
  (A : Type v) [CommRing A] [Algebra B A]

end TopologicalRing
