/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Sites.Family
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-target family of a Grothendieck cover

A bundled Grothendieck cover already contains concrete arrows into one target.
This leaf exposes that data as `SemiRepresentableFamily.Over`, so descent and
family APIs can use a cover without rebuilding its index presentation.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology.Cover

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} {U : C}

/-- The fixed-target family indexed by all arrows of a bundled Grothendieck cover. -/
def family (T : J.Cover U) : SemiRepresentableFamily.Over U where
  index := T.Arrow
  obj := fun I ↦ Over.mk I.f

end CategoryTheory.GrothendieckTopology.Cover
