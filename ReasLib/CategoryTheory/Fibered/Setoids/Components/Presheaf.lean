/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Map
public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Map

/-!
# The presheaf-valued fibrewise-components functor

The map on fibrewise isomorphism classes is invariant under `2`-morphisms, hence defines a
pseudofunctor into a locally discrete bicategory and an ordinary functor from the homotopy
`1`-category. This file owns both constructions and their computation rules.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

end FiberedCategoryOver.Setoids

end CategoryTheory
