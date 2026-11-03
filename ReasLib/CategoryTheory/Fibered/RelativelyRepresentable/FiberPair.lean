/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Slice
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange

/-!
# Fiber-pair criteria for relative representability

This module separates the source-facing fiber-pair condition from the invariant slice-base-change
condition.  The named intermediate predicate lets applications state and transport the recurring
representability hypothesis without repeating its full dependent quantifier.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Functor

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids

namespace Hom

end Hom

namespace relativelyRepresentable

end relativelyRepresentable

end FiberedCategoryOver.Groupoids

end CategoryTheory
