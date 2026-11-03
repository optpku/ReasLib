/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise

/-!
# Cohomology on component slices

Abelian sheaves on a family localization restrict to each component slice, and
their objectwise cohomology is preserved by this restriction.
-/

@[expose] public section

universe w v u z

open CategoryTheory CategoryTheory.Limits
open Opposite

noncomputable section

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)

end CategoryTheory.SemiRepresentableFamily
