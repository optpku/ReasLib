/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Noetherian.Composition
public import ReasLib.RingTheory.Topology.Noetherian.LocalMorphismProperty

/-!
# Stability under composition for morphisms of Noetherian adic rings

Typed compatibility checks for composition stability and its specification API.
-/

@[expose] public section

universe u

open TopologicalRing

#check (TopologicalRing.Noetherian.IsStableUnderComposition :
  (∀ {A B : Type u}
      [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
      [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
      (B →+* A) → Prop) → Prop)

