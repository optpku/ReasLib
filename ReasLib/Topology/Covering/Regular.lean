/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import ReasLib.Topology.Covering.PathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Regular covering maps

A path-connected covering map `p : E → B` is regular at `e : E` when the
image of the induced homomorphism from `π₁(E, e)` to `π₁(B, p e)` is
normal. The regular covering condition gives surjectivity and the
ordinary covering property, which supplies continuity for bundling
`p` as a continuous map.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 3.2.
-/

@[expose] public section

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A path-connected covering map `p : E → B` is regular at `e : E` if the induced image
`p_*(π₁(E,e))` is a normal subgroup of `π₁(B, p e)`. -/
structure IsRegularCoveringMap (p : E → B) (e : E) : Prop where
  /-- The map is surjective and every point of the base has a path-connected evenly covered
  neighborhood. -/
  toIsPathConnectedCoveringMap : IsPathConnectedCoveringMap p
  /-- The image subgroup of the induced homomorphism on fundamental groups at `e` is normal in
  the fundamental group of the base at `p e`. -/
  normal_fundamentalGroup_map_range :
    (FundamentalGroup.map ⟨p, toIsPathConnectedCoveringMap.isCoveringMap.continuous⟩ e).range.Normal

namespace IsRegularCoveringMap

variable {p : E → B} {e : E}

/-- A regular covering map is, in particular, a path-connected covering map. -/
theorem isPathConnectedCoveringMap (hp : IsRegularCoveringMap p e) :
    IsPathConnectedCoveringMap p :=
  hp.toIsPathConnectedCoveringMap

/-- A regular covering map is, in particular, a covering map. -/
theorem isCoveringMap (hp : IsRegularCoveringMap p e) : IsCoveringMap p :=
  hp.isPathConnectedCoveringMap.isCoveringMap

/-- A regular covering map is surjective. -/
theorem surjective (hp : IsRegularCoveringMap p e) : Function.Surjective p :=
  hp.isPathConnectedCoveringMap.surjective

/-- Bundle a regular covering map `p` with the continuity supplied by its covering property. -/
def toContinuousMap (hp : IsRegularCoveringMap p e) : C(E, B) :=
  ⟨p, hp.isCoveringMap.continuous⟩

end IsRegularCoveringMap
