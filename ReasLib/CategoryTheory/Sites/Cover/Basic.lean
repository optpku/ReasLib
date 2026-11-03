/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic API for Grothendieck covers

This leaf contains facts about the canonical arrow family of a bundled Grothendieck cover.  It is
independent of descent, stacks, and sheafification, so those constructions can share the same
owner without importing one another.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology.Cover

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} {U : C}

end CategoryTheory.GrothendieckTopology.Cover
