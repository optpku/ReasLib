/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Constructible.Retrocompact

/-!
# Constructible Sets in Subspaces

The canonical subtype inclusion is used directly, with bridges for
retrocompact and constructible subspaces that Mathlib does not package.
-/

@[expose] public section

universe u

open Set TopologicalSpace
open scoped Set.Notation

namespace Topology

variable {X : Type u} [TopologicalSpace X] [PrespectralSpace X]
variable {T E : Set X}

end Topology
