/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell

/-!
# Fiber restrictions of groupoid-fibred morphisms

The fiberwise functor and its identity, composition, object, and morphism computations.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

variable {X Y : FiberedCategoryOver.Groupoids C}

end FiberedCategoryOver.Groupoids

end CategoryTheory
