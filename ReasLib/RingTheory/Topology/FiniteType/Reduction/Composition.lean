/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.FiniteType.Reduction
public import ReasLib.RingTheory.Topology.WeaklyAdmissible.Composition

/-!
# Finite type on reductions is stable under composition
-/

@[expose] public section

universe u

open TopologicalRing RingHom

namespace RingHom.IsFiniteTypeOnReduction

variable {A B C : Type u}
variable [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A] [IsCountablyIndexed A]
variable [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B] [IsCountablyIndexed B]
variable [CommRing C] [TopologicalSpace C] [IsWeaklyAdmissibleRing C] [IsCountablyIndexed C]

end RingHom.IsFiniteTypeOnReduction

namespace TopologicalRing

end TopologicalRing
