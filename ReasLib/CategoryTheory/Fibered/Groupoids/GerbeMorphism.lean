/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.GerbeMorphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gerbe morphisms of categories fibred in groupoids

The site-local gerbe-morphism property is owned by `CartesianBasedFunctor`. This leaf exposes
transparent groupoid-fibred views through the underlying universe-polymorphic cartesian functor,
without restating its defining conditions.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.Hom

variable {X Y Z : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

namespace IsGerbeMorphism

end IsGerbeMorphism

end FiberedCategoryOver.Groupoids.Hom

end CategoryTheory
