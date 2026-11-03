/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Basic
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.Topology.Algebra.Ring.Taut

/-!
# Taut homomorphisms and ideals of definition
-/

@[expose] public section

universe u v

open TopologicalRing

namespace RingHom.IsTaut

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsPreadicRing A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]
variable [T2Space B] [@CompleteSpace B (IsTopologicalAddGroup.rightUniformSpace B)]

end

end RingHom.IsTaut
