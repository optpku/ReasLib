/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Construction
public import Mathlib.CategoryTheory.Sites.Point.Presheaf
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} (p : Point.{w} J)

variable {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]

end CategoryTheory.GrothendieckTopology.Point

end
