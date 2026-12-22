/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Topology.CountablyIndexed
public import ReasLib.RingTheory.Topology.LocalizeSquare
public import ReasLib.RingTheory.Topology.WeakIdealCompletion.Map
public import ReasLib.RingTheory.Topology.Adic.Weakly

/-!
# Finite type on reductions of weakly admissible rings

A homomorphism of weakly admissible rings is of finite type on reduction when
the induced map on quotients by topological nilradicals is of finite type.
This property is local on countably indexed weakly admissible rings.
-/

@[expose] public section

universe u

open TopologicalRing

namespace RingHom

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A]
  [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B]

/-- The homomorphism `φ : A →+* B` of weakly admissible rings is of finite type
on reduction when the induced map
`A ⧸ topologicalNilradical A →+* B ⧸ topologicalNilradical B` is of finite
type. -/
def IsFiniteTypeOnReduction (φ : A →+* B) : Prop :=
  ∃ h : topologicalNilradical A ≤ (topologicalNilradical B).comap φ,
    (Ideal.quotientMap (topologicalNilradical B) φ h).FiniteType

namespace IsFiniteTypeOnReduction

end IsFiniteTypeOnReduction

end RingHom

namespace TopologicalRing

end TopologicalRing
