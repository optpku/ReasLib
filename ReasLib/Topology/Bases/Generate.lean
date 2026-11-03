/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Bases
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generating Topologies from Bases

Construction and uniqueness API for topologies presented by a basis family.
-/

@[expose] public section

universe u

open Set FiniteInter

namespace TopologicalSpace

variable {X : Type u}

variable [t : TopologicalSpace X]

end TopologicalSpace
