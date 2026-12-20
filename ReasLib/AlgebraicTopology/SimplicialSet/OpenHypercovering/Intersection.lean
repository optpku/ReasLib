/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Matching
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Intersection conditions for open hypercoverings

This module owns the finite-intersection open-cover condition used by open hypercoverings.  The
compatibility predicate is explicit: Stacks' higher matching equation quantifies only over
compatible boundary tuples, while a compatible tuple may still have an empty matching fiber.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace SSet

namespace OpenHypercovering

variable {X : Type u} [TopologicalSpace X]
variable {n : ℕ} {In : Type v} {In1 : Type w}

end OpenHypercovering
end SSet

namespace TopologicalSpace.Opens

variable {X : Type u} [TopologicalSpace X]
variable {n : ℕ} {In : Type v} {In1 : Type w}

namespace IndexedIntersection

/-- The subtype of tuples selected by an indexed intersection's compatibility predicate. -/
abbrev CompatibleTuple
    (compatible : (Fin (n + 2) → In) → Prop) :=
  {i : Fin (n + 2) → In // compatible i}

end IndexedIntersection

/-- A finite indexed family of opens covers each compatible prescribed intersection.

This is the neutral lattice-level owner; hypercoverings use its boundary-compatible
specialization. -/
structure IndexedIntersection
    (d : Fin (n + 2) → In1 → In) (Un : In → Opens X) (Un1 : In1 → Opens X)
    (compatible : (Fin (n + 2) → In) → Prop) : Prop where
  /-- The matching level-`n + 1` opens cover the prescribed finite intersection. -/
  iInf_eq_iSup (i : IndexedIntersection.CompatibleTuple compatible) :
    (⨅ a, Un (i.1 a)) =
      iSup (fun j : SSet.OpenHypercovering.MatchingIndices d i.1 ↦ Un1 j)

end TopologicalSpace.Opens

namespace SSet

namespace OpenHypercovering

variable {X : Type u} [TopologicalSpace X]
variable {n : ℕ} {In : Type v} {In1 : Type w}

namespace Intersection

/-- The subtype of boundary tuples selected by an intersection condition's compatibility
predicate. -/
abbrev CompatibleTuple
    (compatible : (Fin (n + 2) → In) → Prop) :=
  TopologicalSpace.Opens.IndexedIntersection.CompatibleTuple compatible

end Intersection

/-- A generic indexed-intersection condition, exposed under the historical hypercovering path as a
thin bridge to `TopologicalSpace.Opens.IndexedIntersection`. -/
abbrev Intersection
    (d : Fin (n + 2) → In1 → In) (Un : In → Opens X) (Un1 : In1 → Opens X)
    (compatible : (Fin (n + 2) → In) → Prop) : Prop :=
  TopologicalSpace.Opens.IndexedIntersection d Un Un1 compatible

/-- The canonical hypercovering intersection condition, with compatibility fixed to the matching
boundary predicate of the index simplicial set. -/
@[stacks 01H4 "boundary-compatible hypercovering intersection"]
abbrev BoundaryIntersection
    {I : SSet.{v}} {n : ℕ}
    (Un : I.obj (op <| SimplexCategory.mk n) → Opens X)
    (Un1 : I.obj (op <| SimplexCategory.mk (n + 1)) → Opens X) : Prop :=
  Intersection
    (fun a j => I.δ a j) Un Un1 (Boundary.Compatible I)

namespace Intersection

end Intersection

/-- The two-face specialization of the finite-intersection condition. -/
@[stacks 01H3 "pairwise hypercovering condition"]
abbrev PairwiseIntersection
    (d0 d1 : In1 → In) (U0 : In → Opens X) (U1 : In1 → Opens X) : Prop :=
  Intersection ![d0, d1] U0 U1 (fun _ : Fin 2 → In ↦ True)

namespace PairwiseIntersection

end PairwiseIntersection
end OpenHypercovering
end SSet
