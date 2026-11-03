/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Adic.Basic
public import ReasLib.RingTheory.Topology.Adic.Continuity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Topological and adic formal smoothness

@stack 07EC
-/

@[expose] public section

open scoped Topology

universe u v

namespace RingHom

section AlgebraicToTopological

variable {R : Type u} {S : Type v}
variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]
variable [CommRing S] [TopologicalSpace S] [TopologicalRing.IsPreadicRing S]

end AlgebraicToTopological

section FormallyEtale

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end FormallyEtale

section SourceTopology

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end SourceTopology

end RingHom
