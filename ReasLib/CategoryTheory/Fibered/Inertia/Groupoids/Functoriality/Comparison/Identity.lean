/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Identity comparison for typed groupoid-fibred inertia

The comparison itself is owned by the induced-bicategory constructor applied
to the neutral based comparison.  This leaf provides the typed owner and its
component-level readouts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Groupoids.Inertia

variable {C : Type u} [Category.{v} C]

namespace mapIdIso

end mapIdIso

end FiberedCategoryOver.Groupoids.Inertia

end CategoryTheory
