/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
import ReasLib.CategoryTheory.Fibered.Groupoids.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange

/-!
# Faithfulness of relatively representable morphisms

The narrow 02Y8 consequence, separated from fiber-pair representability and the converse
criterion so downstream users can import faithfulness without the full criterion layer.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids.relativelyRepresentable

end FiberedCategoryOver.Groupoids.relativelyRepresentable

end CategoryTheory
