/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Basis.Cover

/-!
# The sheaf condition on a topological basis

This file compares the explicit basis-cover condition with the canonical sheaf condition for
the induced Grothendieck topology.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

variable {X : Type u} [TopologicalSpace X]
variable {B : Set (Opens X)}

namespace CategoryTheory.Presheaf

end CategoryTheory.Presheaf
