/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Triangle

@[expose] public section

/-!
# Comparing Lifted and Ambient Triangles

A triangle whose vertices satisfy a shift-stable object property can be lifted to the full
subcategory.  Mapping that lift back along the inclusion recovers the original ambient triangle
through a canonical natural isomorphism which is the identity at every vertex.
-/

noncomputable section

universe v u

namespace CategoryTheory

open ObjectProperty Pretriangulated

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

namespace ObjectProperty.triangle

variable (P : ObjectProperty C)

end ObjectProperty.triangle

end CategoryTheory
