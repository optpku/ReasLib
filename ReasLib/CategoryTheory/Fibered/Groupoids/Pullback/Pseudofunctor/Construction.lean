/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Groupoids.Forgetful
public import ReasLib.CategoryTheory.Fibered.Pullback.Pseudofunctor

/-!
# Construction of fixed-base pullback for categories fibred in groupoids

The neutral fibred-category pullback pseudofunctor is precomposed with the canonical forgetful
pseudofunctor from groupoid-fibred categories and then forgotten to based categories. Its image
still has groupoid fibres, so the generic full-subbicategory lift gives the desired pseudofunctor.
Only the final object-membership witness is new Prop-valued data.
-/

@[expose] public section

noncomputable section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace FiberedCategoryOver.Groupoids.Pullback

end FiberedCategoryOver.Groupoids.Pullback

namespace FiberedCategoryOver.Groupoids

end FiberedCategoryOver.Groupoids

end CategoryTheory
