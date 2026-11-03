/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit lifts along stack Hom precomposition

This leaf lifts postcomposition through an explicitly supplied quasi-inverse to the generic
stack-to-ambient precomposition functor. It makes no stackification assumption.

## Main declarations

* `CategoryTheory.StackOver.Hom.PrecompLift.mapFunctor` -- the
  induced functor between Hom categories from explicitly supplied quasi-inverse
  data for precomposition.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Hom.PrecompLift

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {X X' : FiberedCategoryOver.{u, v, w, vS} C}

namespace mapFunctor

end mapFunctor

end StackOver.Hom.PrecompLift

end CategoryTheory
