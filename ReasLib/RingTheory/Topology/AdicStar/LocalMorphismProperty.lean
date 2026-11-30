/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Topology.AdicStar
public import ReasLib.RingTheory.Topology.LocalizeSquare

/-!
# Local properties of morphisms of adic* rings

A property of morphisms of `WAdm^{adic*}` is local when it is stable under
étale weak-ideal completion squares, descends along those squares when
`A → A'` is faithfully flat, and is stable under finite products of targets.
-/

@[expose] public section

universe u

namespace TopologicalRing.IsAdicStarRing

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
    (B →+* A) → Prop)

namespace IsLocalMorphismProperty

variable {P}

section LocalizeSquare

variable {A B A' B' : Type u}
variable [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
variable [CommRing B] [TopologicalSpace B] [IsAdicStarRing B]
variable [CommRing A'] [Algebra A A'] [Algebra.Etale A A']
variable [CommRing B'] [Algebra B B'] [Algebra.Etale B B']

end LocalizeSquare

variable {ι : Type u} [Finite ι] {A : ι → Type u} {B : Type u}
variable [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
variable [∀ i, IsAdicStarRing (A i)]
variable [CommRing B] [TopologicalSpace B] [IsAdicStarRing B]

end IsLocalMorphismProperty

end TopologicalRing.IsAdicStarRing
