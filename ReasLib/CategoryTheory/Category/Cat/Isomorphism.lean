/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms in the category of categories

An isomorphism in `Cat` is precisely the data needed to make its underlying functor an
equivalence.  This leaf exposes the forward implication as a reusable typeclass bridge.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.Cat.Hom

variable {C D : Cat.{v, u}}

end CategoryTheory.Cat.Hom
