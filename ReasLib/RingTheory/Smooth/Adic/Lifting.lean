/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.PNat.Notation
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Smooth.Adic.Basic

/-!
# Lifting for adically formally smooth maps

@stack 07NJ
-/

@[expose] public section

open scoped Topology

universe u v w

namespace RingHom

section

variable {R : Type u} {S : Type v} {A : Type w}
variable [CommRing R]
variable [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

end

end RingHom
