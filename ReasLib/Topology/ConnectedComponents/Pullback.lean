/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.ConnectedComponents.Clopen
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.Topology.WLocal

/-!
# Connected-components pullbacks

Pullbacks of the connected-components quotient along maps from profinite spaces
are spectral. Their components are identified with the profinite factor, and
W-locality and closed points are preserved by the projection.
-/

@[expose] public section

open Set

universe u v w

namespace ConnectedComponents

variable {X : Type u} {T : Type v} [TopologicalSpace X] [TopologicalSpace T]

/-- The cartesian pullback of the connected-components quotient along a continuous
map, realized as a subspace of the product. -/
abbrev pullback (f : C(T, ConnectedComponents X)) : Type (max u v) :=
  {point : X × T // mk point.1 = f point.2}

variable {f : C(T, ConnectedComponents X)}

/-- The projection of the connected-components pullback to the original space. -/
def pullback.fst : pullback f → X := fun point ↦ point.1.1

/-- The projection of the connected-components pullback to the base-change space. -/
def pullback.snd : pullback f → T := fun point ↦ point.1.2

/-- The comparison map sends a commutative cone to the connected-components
pullback. -/
def pullback.comparison {Y : Type w} [TopologicalSpace Y] {g : Y → X} {p : Y → T}
    (hcomm : ∀ y, mk (g y) = f (p y)) : Y → pullback f :=
  fun y ↦ ⟨(g y, p y), hcomm y⟩

variable [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

variable {Y : Type w} [TopologicalSpace Y] {g : Y → X} {p : C(Y, T)}

namespace pullback

end pullback

end ConnectedComponents
