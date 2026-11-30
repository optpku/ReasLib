/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Topology.Noetherian
public import ReasLib.RingTheory.Topology.FiniteProducts
public import ReasLib.RingTheory.Topology.LocalizeSquare

/-!
# Local properties of morphisms of Noetherian adic rings

Local properties ascend along étale completion squares, descend along such
squares with faithfully flat source base change, and pass to finite products.
-/

@[expose] public section

universe u

namespace TopologicalRing.Noetherian

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop)

namespace IsLocalMorphismProperty

variable {P}

section LocalizeSquare

variable {A B A' B' : Type u}
variable [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
variable [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B]
variable [CommRing A'] [Algebra A A'] [Algebra.Etale A A'] [IsNoetherianRing A']
variable [CommRing B'] [Algebra B B'] [Algebra.Etale B B'] [IsNoetherianRing B']

end LocalizeSquare

variable {ι : Type u} [Finite ι] {A : ι → Type u} {B : Type u}
variable [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
variable [∀ i, IsAdicRing (A i)] [∀ i, IsNoetherianRing (A i)]
variable [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B]

end IsLocalMorphismProperty

end TopologicalRing.Noetherian
