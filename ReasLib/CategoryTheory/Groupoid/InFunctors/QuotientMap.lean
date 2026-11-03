/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors.Comparison
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import Mathlib.CategoryTheory.Grothendieck

/-!
# Maps of quotients of groupoids in functors

A morphism of groupoids in functors induces a functor between their
Grothendieck constructions commuting strictly with projection to the base.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GroupoidInFunctors
