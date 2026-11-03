/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.Topology.Algebra.Ring.Taut
public import ReasLib.RingTheory.Topology.TopologicalNilradical

/-!
# Taut ascent of weakly pre-admissible rings
-/

@[expose] public section

universe u v

namespace TopologicalRing.Ideal.IsWeakIdealOfDefinition

end TopologicalRing.Ideal.IsWeakIdealOfDefinition

namespace RingHom.IsTaut

end RingHom.IsTaut

open scoped Topology
open TopologicalRing
open TopologicalRing.Ideal

namespace RingHom

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A]
variable [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B]

namespace IsTaut

end IsTaut

end RingHom
