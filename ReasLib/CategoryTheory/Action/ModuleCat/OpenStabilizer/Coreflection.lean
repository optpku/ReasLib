/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Submodule

/-!
# Coreflection to actions with open stabilizers

The invariant submodule of open-stabilizer elements is functorial and is right adjoint to the
inclusion of discrete continuous module actions into all algebraic module actions.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Topology

universe u v

namespace CategoryTheory.Action.ModuleCat.OpenStabilizer

noncomputable section

variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end

end CategoryTheory.Action.ModuleCat.OpenStabilizer
