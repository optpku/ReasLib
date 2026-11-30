/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs

/-!
# Baire topological additive groups

This leaf packages the passage from completeness and a countably generated
neighborhood filter at zero to the canonical `BaireSpace` API.

@stack 0CQU
-/

@[expose] public section

open scoped Topology

universe u

section TopologicalAddGroup

variable {M : Type u} [TopologicalSpace M]
variable [addGroup : AddGroup M] [topologicalAddGroup : IsTopologicalAddGroup M]
variable [countablyGenerated : (nhds (0 : M)).IsCountablyGenerated]
variable [completeSpace : @CompleteSpace M (IsTopologicalAddGroup.rightUniformSpace M)]

include addGroup topologicalAddGroup countablyGenerated completeSpace

end TopologicalAddGroup

section LinearTopology

variable {M : Type u} [TopologicalSpace M]
variable [addCommGroup : AddCommGroup M] [topologicalAddGroup : IsTopologicalAddGroup M]
variable [linearTopology : IsLinearTopology ℤ M]
variable [countablyGenerated : (nhds (0 : M)).IsCountablyGenerated]
variable [completeSpace : @CompleteSpace M (IsTopologicalAddGroup.rightUniformSpace M)]

include addCommGroup topologicalAddGroup linearTopology countablyGenerated completeSpace

namespace AddSubgroup

end AddSubgroup

end LinearTopology
