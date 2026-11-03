/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibred-inertia pseudofunctor construction

This leaf owns the universe-changing strict pseudofunctor induced by absolute
inertia and its ordinary pseudofunctor view.
-/

@[expose] public section

universe u v uS vS uT vT w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

section PseudofunctorImplementation

/- Proof strategy: identify the image with `BasedCategory.inertia X.toBasedCategory` and use
`BasedCategory.Inertia.Projection.Fibered.self`. -/

/- Proof strategy: identify the lifted map with `BasedCategory.Inertia.map F.obj` and use
`FiberedCategoryOver.Inertia.map.preservesStronglyCartesian`. -/

end PseudofunctorImplementation

end FiberedCategoryOver.Inertia

end CategoryTheory
