/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Topology.FiniteProducts
public import ReasLib.RingTheory.Topology.LocalizeSquare
public import ReasLib.RingTheory.Topology.WeakIdealCompletion.Map
public import ReasLib.RingTheory.Topology.WeakIdealCompletion.Properties

/-!
# Local properties of morphisms of countably indexed weakly admissible rings

A property of morphisms of countably indexed weakly admissible rings is local
when it is stable under étale weak-ideal completion squares, descends along
those squares when `A → A'` is faithfully flat, and is stable under finite
products of targets.
-/

@[expose] public section

universe u

namespace TopologicalRing

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A] [IsCountablyIndexed A]
    [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B] [IsCountablyIndexed B],
    (B →+* A) → Prop)

namespace IsLocalMorphismProperty

variable {P}

section LocalizeSquare

variable {A B A' B' : Type u}
variable [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A] [IsCountablyIndexed A]
variable [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B] [IsCountablyIndexed B]
variable [CommRing A'] [Algebra A A'] [Algebra.Etale A A']
variable [CommRing B'] [Algebra B B'] [Algebra.Etale B B']

end LocalizeSquare

variable {ι : Type u} [Finite ι] {A : ι → Type u} {B : Type u}
variable [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
variable [∀ i, IsWeaklyAdmissibleRing (A i)] [∀ i, IsCountablyIndexed (A i)]
variable [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B] [IsCountablyIndexed B]

end IsLocalMorphismProperty

end TopologicalRing
