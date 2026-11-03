/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Representable.Setoids
public import ReasLib.CategoryTheory.Fibered.Representable.Presentation
import StacksCheckRecall

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable (P : FiberedCategoryOver.Groupoids C)
variable {X X' : C}

/- Lemma 4.40.2 (1): a category fibred in groupoids is representable if and only if it is
fibred in setoids and its presheaf of fiberwise isomorphism classes is representable. -/

/- Lemma 4.40.2 (2): two presentations by slice projections have isomorphic representing
objects, compatibly with the presentations up to a `2`-isomorphism. -/

end CategoryTheory
