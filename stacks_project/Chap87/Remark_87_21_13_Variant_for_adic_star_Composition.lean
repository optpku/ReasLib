/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.AdicStar.Composition

/-!
# Composition stability for continuous homomorphisms of adic-star rings

The composition-stability predicate, its characterization, and its application
lemma are supplied by the shared ring-theoretic owner.
-/

@[expose] public section

open TopologicalRing

universe u

/- Remark 87.21.13 (Variant for adic-star): composition stability for continuous
homomorphisms of adic-star rings. -/
#check (TopologicalRing.IsAdicStarRing.IsStableUnderComposition :
  (∀ {A B : Type u}
      [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
      [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
      (B →+* A) → Prop) → Prop)

