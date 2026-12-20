/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom

/-!
# W-local spectral spaces

A spectral space is w-local when its closed points form a closed set and every
point specializes to a unique closed point. A map of w-local spaces is w-local
when it is spectral and sends closed points to closed points.
-/

@[expose] public section

open Set

universe u v w

/-- A spectral space is w-local when the set of closed points is closed and every
point specializes to a unique closed point. -/
@[mk_iff, stacks 096A]
class WLocalSpace (X : Type u) [TopologicalSpace X] : Prop extends SpectralSpace X where
  /-- The set of closed points is a closed subset. -/
  isClosed_closedPoints : IsClosed (closedPoints X)
  /-- Every point specializes to a unique closed point. -/
  existsUnique_specializes_mem_closedPoints :
    ∀ x : X, ∃! y ∈ closedPoints X, x ⤳ y

/-- A continuous map of w-local spaces is w-local when it is spectral and sends
closed points to closed points. -/
@[mk_iff, stacks 096A]
class IsWLocalMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [WLocalSpace X] [WLocalSpace Y] (f : X → Y) : Prop where
  /-- A w-local map is spectral. -/
  isSpectralMap : IsSpectralMap f
  /-- A w-local map sends closed points to closed points. -/
  mapsTo_closedPoints : MapsTo f (closedPoints X) (closedPoints Y)

namespace WLocalSpace

end WLocalSpace

namespace IsWLocalMap

/-- The identity map of a w-local space is w-local. -/
instance id {X : Type u} [TopologicalSpace X] [WLocalSpace X] : IsWLocalMap (id : X → X) where
  isSpectralMap := isSpectralMap_id
  mapsTo_closedPoints := mapsTo_id _

end IsWLocalMap

namespace IsClosed

end IsClosed
