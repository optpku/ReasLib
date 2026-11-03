/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Local
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.GerbeMorphism
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Gerbe morphisms of fibred categories

The universe-polymorphic owner is `CartesianBasedFunctor.IsGerbeMorphism`. This file exposes its
fixed-universe view for the bicategorical hom-category of fibred categories, together with
readouts in the established unlifted Hom-presheaf language.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Hom

variable {X Y Z : FiberedCategoryOver.{u, v, w, vS} C}

end FiberedCategoryOver.Hom

end CategoryTheory
