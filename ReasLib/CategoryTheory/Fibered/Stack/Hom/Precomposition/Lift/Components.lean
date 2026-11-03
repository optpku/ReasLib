/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition.Lift.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Components of precomposition lift comparisons

This leaf specializes the component API for generic quasi-inverse lifts to precomposition
between stack and ambient Hom categories.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Hom.PrecompLift.mapFunctor

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {X X' : FiberedCategoryOver.{u, v, w, vS} C}

namespace comparisonIso.hom

end comparisonIso.hom

namespace comparisonIso.inv

end comparisonIso.inv

namespace choiceIso.hom

end choiceIso.hom

namespace choiceIso.inv

end choiceIso.inv

end StackOver.Hom.PrecompLift.mapFunctor

end CategoryTheory
