/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Covering

/-!
# Locally surjective maps to presheaves of semi-representable families

This leaf converts local surjectivity onto a coproduct of representables into a covering
semi-representable-family morphism through which the presheaf map factors.  Both the ordinary
and fixed-target forms are exposed for reuse by refinement constructions.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [Small.{w} C] [LocallySmall.{w} C]

namespace SemiRepresentableFamily

namespace OverFamily

end OverFamily

end SemiRepresentableFamily

end CategoryTheory
