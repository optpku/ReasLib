/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Irreducible
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps and Irreducible Components

This module specializes Mathlib's irreducible-component correspondence for
open maps to irreducible fibers and packages its useful computations.
-/

@[expose] public section

universe u v

open Set

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y}

namespace IsOpenMap

end IsOpenMap

