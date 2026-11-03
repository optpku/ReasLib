/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Cohomology
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Augmentation

/-!
# Cohomology on simplicial family localizations

Objectwise cohomology on the total localization site compares with cohomology
on each component slice of a simplicial stage.
-/

@[expose] public section

universe w v u z

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (K : SimplicialObject (FormalCoproduct.{w} C))

end CategoryTheory.SemiRepresentableFamily
