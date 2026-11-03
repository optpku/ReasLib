/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.QuasiCompact.Basis
public import ReasLib.Topology.Opens.QuasiCompact

/-!
# Topological bases and the canonical site of opens

This file translates ordinary basis and compactness hypotheses into the generic site-level
properties used by sheaf presentation theorems.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.Opens
