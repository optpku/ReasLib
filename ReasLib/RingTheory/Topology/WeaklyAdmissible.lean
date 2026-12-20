/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import ReasLib.RingTheory.Topology.Adic.Complete

/-!
# Weak ideals of definition and weakly admissible rings

A weak ideal of definition is an open ideal of topologically nilpotent elements.
A linearly topologized ring is weakly pre-admissible when it has such an ideal, and
weakly admissible when it is weakly pre-admissible and complete, including
separated.
-/

@[expose] public section

universe u

namespace TopologicalRing

section

variable {R : Type u} [CommRing R] [TopologicalSpace R]

/-- An element of a commutative topological ring is topologically nilpotent when
its powers converge to zero. -/
def IsTopologicallyNilpotent (f : R) : Prop :=
  _root_.IsTopologicallyNilpotent f

namespace Ideal

/-- An ideal is a weak ideal of definition when it is open and every element is
topologically nilpotent. -/
def IsWeakIdealOfDefinition (I : Ideal R) : Prop :=
  IsOpen (I : Set R) ∧ ∀ f ∈ I, IsTopologicallyNilpotent f

namespace IsWeakIdealOfDefinition

end IsWeakIdealOfDefinition

end Ideal

/-- A weakly pre-admissible ring is a linearly topologized topological ring that
has a weak ideal of definition. -/
class IsWeaklyPreadmissibleRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsTopologicalRing R, IsLinearTopology R R where
  /-- A weakly pre-admissible ring has a weak ideal of definition. -/
  exists_ideal_isWeakIdealOfDefinition : ∃ I : Ideal R, Ideal.IsWeakIdealOfDefinition I

/-- A weakly admissible ring is a complete separated weakly pre-admissible ring. -/
class IsWeaklyAdmissibleRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsWeaklyPreadmissibleRing R where
  /-- The ambient topology is separated. -/
  isT2 : T2Space R
  /-- The ambient additive uniformity is complete. -/
  isComplete : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R)

/-- A weakly admissible ring is separated. -/
instance instT2SpaceOfIsWeaklyAdmissibleRing [h : IsWeaklyAdmissibleRing R] : T2Space R :=
  h.isT2

/-- A weakly admissible ring is complete for its additive uniformity. -/
instance instCompleteSpaceOfIsWeaklyAdmissibleRing [h : IsWeaklyAdmissibleRing R] :
    @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := h.isComplete

end

end TopologicalRing
