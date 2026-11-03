/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Refining Opens and Open Covers by Bases

Canonical decompositions of opens, and refinements of indexed open covers, by members of a
topological basis.
-/

@[expose] public section

universe u v

open Set

namespace TopologicalSpace.IsTopologicalBasis

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.IsTopologicalBasis

namespace TopologicalSpace.Opens

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.Opens
