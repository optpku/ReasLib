/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.LeftLegDiagonal.Basic

/-!
# Computations for left-leg diagonal squares

Projection, object, morphism, comparison-isomorphism, and square readouts for the ordinary
left-leg diagonal construction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory.Limits

universe vU vX vV vY uU uX uV uY

namespace CategoricalPullback.CatCommSqOver.LeftLegDiagonal

variable {U : Type uU} [Category.{vU} U]
variable {X : Type uX} [Category.{vX} X]
variable {V : Type uV} [Category.{vV} V]
variable {Y : Type uY} [Category.{vY} Y]
variable {F : X ⥤ Y} {G : V ⥤ Y}

namespace map

end map

namespace iso

end iso

namespace square

end square

end CategoricalPullback.CatCommSqOver.LeftLegDiagonal

end CategoryTheory.Limits
