/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Composition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Composition comparison for typed set-fibred inertia

The comparison is the induced-bicategory lift of the neutral based composition
comparison. Component formulas keep downstream code independent of constructors.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Sets.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

namespace mapCompIso

end mapCompIso

end FiberedCategoryOver.Sets.Inertia

end CategoryTheory
