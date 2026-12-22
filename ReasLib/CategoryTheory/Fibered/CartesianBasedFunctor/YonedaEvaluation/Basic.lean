/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universe-polymorphic cartesian Yoneda evaluation

This neutral leaf owns only the cartesian slice-functor category and evaluation at the identity
slice object. It assumes neither a cleavage nor a bundled fixed-universe fibred-category owner.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor
open Functor.Fiber

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CartesianBasedFunctor.Yoneda

/-- The category of cartesian based functors from the slice projection `C/U` to `p : S ⥤ C`.

Unlike a hom-category in a fixed `FiberedCategoryOver` bicategory, this owner allows the total
category `S` and the slice category to occupy unrelated universes. -/
@[stacks 0GWI "universe-polymorphic cartesian Yoneda hom"]
abbrev hom (p : S ⥤ C) (U : C) :=
  CartesianBasedFunctor (Over.forget U) p

namespace evaluation

end evaluation

end CartesianBasedFunctor.Yoneda

end CategoryTheory
