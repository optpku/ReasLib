/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Algebra.Group.GroupTopology
public import Mathlib.Topology.Maps.Basic
public import ReasLib.Topology.Discrete.FunctionSpace

/-!
# Pointwise topology on permutation groups

The pointwise topology on `Equiv.Perm E` is induced by the inclusion into `E → E`.  When `E` is
discrete, it makes the permutation group a topological group.
-/

@[expose] public section

universe u

namespace Equiv.Perm

variable {E : Type u} [TopologicalSpace E]

/-- The pointwise topology on permutations, induced by their underlying functions. -/
@[stacks 0BMC "pointwise topology on a permutation group"]
def pointwiseTopology : TopologicalSpace (Equiv.Perm E) :=
  TopologicalSpace.induced (fun σ : Equiv.Perm E ↦ (σ : E → E)) inferInstance

section Discrete

variable [DiscreteTopology E]

/-- The pointwise topology is canonical on the permutation group of a discrete space. -/
@[stacks 0BMC "pointwise topology on a discrete permutation group"]
instance pointwiseTopologicalSpace : TopologicalSpace (Equiv.Perm E) :=
  pointwiseTopology

end Discrete

end Equiv.Perm
