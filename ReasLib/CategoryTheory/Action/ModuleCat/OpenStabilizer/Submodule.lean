/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

/-!
# The open-stabilizer submodule

For an algebraic `R`-linear action of a topological group, the elements with open stabilizer form
a canonical invariant submodule.  This is the concrete object underlying the open-stabilizer
coreflection.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Topology

universe u v

namespace CategoryTheory.Action.ModuleCat.OpenStabilizer

variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CategoryTheory.Action.ModuleCat.OpenStabilizer
