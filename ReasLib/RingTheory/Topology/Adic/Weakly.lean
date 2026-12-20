/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Ring.Ideal
public import ReasLib.RingTheory.Topology.Adic.Complete

/-!
# Weakly pre-adic and weakly adic rings
-/

@[expose] public section

universe u

namespace TopologicalRing

section

variable {R : Type u} [CommRing R] [TopologicalSpace R]

namespace Ideal

/-- An ideal is weakly adic when the closures of its powers are open and form a
fundamental system of neighborhoods of `0`. -/
def IsWeaklyAdic [IsTopologicalRing R] (I : Ideal R) : Prop :=
  (∀ n : ℕ, IsOpen ((I ^ n).closure : Set R)) ∧
    (nhds (0 : R)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ ((I ^ n).closure : Set R))

end Ideal

/-- A weakly pre-adic ring is a linearly topologized topological ring for which some
ideal is weakly adic. -/
class IsWeaklyPreadicRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsTopologicalRing R, IsLinearTopology R R where
  /-- A weakly pre-adic ring has a weakly adic ideal. -/
  exists_ideal_isWeaklyAdic : ∃ I : Ideal R, Ideal.IsWeaklyAdic I

/-- A weakly adic ring is a complete separated weakly pre-adic ring. -/
class IsWeaklyAdicRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsWeaklyPreadicRing R where
  /-- The ambient topology is separated. -/
  isT2 : T2Space R
  /-- The ambient additive uniformity is complete. -/
  isComplete : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R)

/-- A weakly adic ring is separated. -/
instance instT2SpaceOfIsWeaklyAdicRing [h : IsWeaklyAdicRing R] : T2Space R :=
  h.isT2

/-- A weakly adic ring is complete for its additive uniformity. -/
instance instCompleteSpaceOfIsWeaklyAdicRing [h : IsWeaklyAdicRing R] :
    @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := h.isComplete

end

end TopologicalRing
