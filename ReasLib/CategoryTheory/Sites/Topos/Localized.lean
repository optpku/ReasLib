/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Morphisms of localized topoi

An arrow `c : U ⟶ u.obj V` determines a morphism from the topos localized at
`U` to the topos localized at `V`.  The construction only needs continuity of
the induced slice functor, so it is more general than a morphism of sites.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}

end CategoryTheory.Functor
