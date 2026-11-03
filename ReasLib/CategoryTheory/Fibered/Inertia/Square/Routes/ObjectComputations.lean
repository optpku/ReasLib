/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Routes.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object computations for routes in the relative-inertia square

This leaf records the underlying functors and object actions of the three canonical
routes. Morphism formulas are kept in `Routes.MorphismComputations`.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory
namespace BasedCategory

open BasedNatIso BasedNatTrans
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

namespace RelativeInertia
namespace Square

/- Proof strategy: unfold `toTarget`. -/

/- Proof strategy: unfold `viaTarget`. -/

/- Proof strategy: unfold `viaSource`. -/

end Square
end RelativeInertia
end BasedCategory
end CategoryTheory
