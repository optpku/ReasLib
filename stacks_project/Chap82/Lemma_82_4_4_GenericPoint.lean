/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Topology.GenericPoint

/-!
# Generic points of irreducible components of a subset

A point of a topological space is a generic point of an irreducible component of a subset `T`
when, as a point of the subspace `T`, it lies in `genericPoints T`. On a scheme, for a closed
subset this matches membership in `minimalSpecializationPoints`.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace IsGenericPoint

/- A point `x` is a generic point of an irreducible component of a subset `T`. -/
#check (IsGenericPoint.ofIrreducibleComponent :
  ∀ {X : Type u} [TopologicalSpace X] (x : X) (T : Set X),
    Prop)

/- Membership in `ofIrreducibleComponent` unpacks as subspace membership in `genericPoints`. -/

/- A generic point of an irreducible component of `T` lies in `T`. -/

/- On a scheme, for a closed subset `T`, generic points of irreducible components of `T` are the
minimal specialization points of `T`. Closed subsets of schemes are sober, so these notions
match; the unrestricted statement is false. -/

end IsGenericPoint
