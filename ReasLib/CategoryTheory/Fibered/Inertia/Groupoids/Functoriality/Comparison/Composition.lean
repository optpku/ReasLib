/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Composition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Composition comparison for typed groupoid-fibred inertia

The typed composition comparison is the induced-bicategory lift of the
neutral based comparison.  Component formulas are kept here so clients do
not need to unfold either constructor.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Groupoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

namespace mapCompIso

end mapCompIso

end FiberedCategoryOver.Groupoids.Inertia

end CategoryTheory
