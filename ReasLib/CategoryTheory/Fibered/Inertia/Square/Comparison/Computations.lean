/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Routes.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison computations in the relative-inertia square

This module exposes the explicit and packaged component formulas for the
canonical comparison between the two routes.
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

/- Proof strategy: unfold `comparisonIso.app` and use `RelativeInertia.isoMk.hom`. -/

/- Proof strategy: unfold `comparisonIso.app` and use `RelativeInertia.isoMk.inv`. -/

/- Proof strategy: unfold `comparisonIso` and use `BasedNatIso.ofComponents.hom.app`. -/

/- Proof strategy: unfold `comparisonIso` and use `BasedNatIso.ofComponents.inv.app`. -/

end Square

end RelativeInertia

end BasedCategory
end CategoryTheory
