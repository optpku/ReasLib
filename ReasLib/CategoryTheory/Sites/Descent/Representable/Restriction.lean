/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Representable

/-!
# Representability after restriction to a slice site

This module compares representability after multiplying by a representable sheaf with
representability after restriction to the corresponding slice site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.GrothendieckTopology.RepresentableDescent

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable (J : GrothendieckTopology C) [J.Subcanonical]
variable {S X : C}

variable {I : Type (max u v)} {Y : I → C} (p : ∀ i, Y i ⟶ S)

end CategoryTheory.GrothendieckTopology.RepresentableDescent
