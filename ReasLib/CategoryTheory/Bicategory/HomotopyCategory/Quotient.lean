/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# The homotopy-category quotient pseudofunctor

This file packages the homwise connected-component projections into the canonical pseudofunctor
from a bicategory to the locally discrete bicategory on its homotopy category.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Bicategory.HomotopyCategory

open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace quotient

/-- The canonical projection from a hom-category to the discrete category on its connected
components. -/
@[stacks 04SC "homwise connected-component quotient"]
def hom (X Y : B) :
    (X ⟶ Y) ⥤ Discrete (ConnectedComponents (X ⟶ Y)) :=
  ConnectedComponents.quotient (X ⟶ Y)

end quotient

end CategoryTheory.Bicategory.HomotopyCategory
