/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor

/-!
# The prestack condition for fibered categories

A category fibered over a site is a prestack when its canonical fiber
pseudofunctor satisfies descent for morphisms.  This is the layer below
`IsStack.OnSite`: it records sheafness of all fiber Hom presheaves, without
requiring effectiveness of descent for objects.

## Main declarations

* `CategoryTheory.IsPrestack.OnSite` -- the prestack condition on a projection functor.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {J : GrothendieckTopology C} {p : S ⥤ C}

end CategoryTheory
