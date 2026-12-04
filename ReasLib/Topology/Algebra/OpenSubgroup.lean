/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.MulAction

/-!
# Open stabilizers of discrete actions

For a continuous group action on a discrete space, the stabilizer of a point is
open. It is the preimage of the open singleton containing that point under its
orbit map. `OpenSubgroup.stabilizer` bundles this stabilizer as an open subgroup.
-/

@[expose] public section

namespace OpenSubgroup

universe u v

/-- The open subgroup stabilizing a point of a continuous action on a discrete space. -/
noncomputable def stabilizer (G : Type u) {A : Type v} [Group G] [TopologicalSpace G]
    [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] [DiscreteTopology A]
    (a : A) : OpenSubgroup G where
  toSubgroup := MulAction.stabilizer G a
  isOpen' := stabilizer_isOpen G a

end OpenSubgroup
