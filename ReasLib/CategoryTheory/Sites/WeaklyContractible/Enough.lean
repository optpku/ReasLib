/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Enough weakly contractible objects

Coverings by weakly contractible objects characterize the enough-objects predicates for
chosen coverages and for Grothendieck topologies.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

namespace HasEnoughObjectsWithProperty

end HasEnoughObjectsWithProperty

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Coverage

variable {C : Type u} [Category.{v} C] (K : Coverage C)

namespace HasEnoughObjectsWithProperty

end HasEnoughObjectsWithProperty

end CategoryTheory.Coverage
