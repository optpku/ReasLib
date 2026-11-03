/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.RingTheory.Topology.Adic.Weakly

/-!
# Finitely generated weakly adic ideals
-/

@[expose] public section

universe u

open TopologicalRing

namespace TopologicalRing.Ideal.IsWeaklyAdic

variable {A : Type u} [CommRing A] [TopologicalSpace A]
variable [IsTopologicalRing A] [IsLinearTopology A A] [T2Space A]
variable [@CompleteSpace A (IsTopologicalAddGroup.rightUniformSpace A)]

end TopologicalRing.Ideal.IsWeaklyAdic

namespace TopologicalRing.IsWeaklyAdicRing

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsWeaklyAdicRing A]

end TopologicalRing.IsWeaklyAdicRing
