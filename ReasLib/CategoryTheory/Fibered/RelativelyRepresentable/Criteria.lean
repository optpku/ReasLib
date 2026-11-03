/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Faithful
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.FiberPair
public import ReasLib.CategoryTheory.Fibered.Representable.Setoids

/-!
# Recognition criteria for relative representability

Relative representability forces representability of the fiberwise-iso-class presheaves of slice
base changes. Together with the faithfulness leaf and the converse fiber-pair criterion, this
gives both fiberwise and total-functor recognition statements.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids

namespace relativelyRepresentable

end relativelyRepresentable

end FiberedCategoryOver.Groupoids

end CategoryTheory
