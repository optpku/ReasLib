/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InSets.Hom.OneCell

/-!
# Fiber restrictions of set-fibred morphisms

The fiberwise functor and its identity, composition, object, and morphism computations.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

variable {X Y : FiberedCategoryOver.Sets C}

end FiberedCategoryOver.Sets

end CategoryTheory
