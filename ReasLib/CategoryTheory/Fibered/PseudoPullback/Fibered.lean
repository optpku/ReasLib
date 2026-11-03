/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cartesian
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit pseudo-pullbacks as fibred categories

This application leaf bundles the generic cartesian pseudo-pullback construction in
`FiberedCategoryOver`. Keeping it separate prevents the generic cartesian API from depending on
the application-facing bicategory of fibred categories.
-/

@[expose] public section

universe u v uX vX uY vY uS vS w vT

namespace CategoryTheory

open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace BasedCategory.PseudoPullback

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

end BasedCategory.PseudoPullback

namespace FiberedCategoryOver

variable {X Y S : FiberedCategoryOver.{u, v, w, vT} C}

end FiberedCategoryOver

end CategoryTheory
