/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.Topology.Opens.Instances
import Mathlib.Tactic.CrossRefAttribute

/-!
# Indexed covers of an open subset

This leaf bridges a lattice presentation `⨆ i, 𝒰 i = U` of an indexed open cover with the
corresponding family in the slice category `Over U` and its site-theoretic covering property.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

universe u v

namespace TopologicalSpace.Opens.Cover

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.Opens.Cover

