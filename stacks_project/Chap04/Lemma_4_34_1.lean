/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Equivalence

@[expose] public section

universe u v w

namespace CategoryTheory
namespace FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, max w (max u v), v} C}

/- Lemma 4.34.1 (1): in the fixed `2`-category of categories fibred over `C`,
relative inertia is bicategorically equivalent to the self-two-fibre-product of the relative
diagonal, via the canonical comparison. -/

/- Lemma 4.34.1 (2): the projection from relative inertia to `C` is fibred. -/

end FiberedCategoryOver
end CategoryTheory
