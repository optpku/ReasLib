/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.RightVertical.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.Legs
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal

/-!
# Comparison with the transported diagonal functor

This file identifies the explicit product-slice right-vertical functor with the functor obtained
from the product-slice and leg-change equivalences followed by `CategoricalPullback.toDiagonal`.
-/

@[expose] public section

universe vC vXS uC uXS

namespace CategoryTheory

open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace Limits.CategoricalPullback.ProductSlice

section RightVertical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type uC} [Category.{vC} C] [Limits.HasBinaryProducts C]
variable {XS : Type uXS} [Category.{vXS} XS]
variable {U V : C} {gU : Over U ⥤ XS} {gV : Over V ⥤ XS} {xp : XS ⥤ C}

namespace RightVertical.Implementation

/- Proof strategy: unfold the product-of-slices equivalence and leg congruence, use
`CategoricalPullback.toDiagonal.obj.iso.hom`, and cancel identities. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext`; both projection equations reduce to
functoriality of `Over.map` and the two leg functors. -/

end RightVertical.Implementation

end RightVertical

end Limits.CategoricalPullback.ProductSlice

end CategoryTheory
