/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.Split
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-!
# Strictification of fibred categories

This module exposes strictification independently of any textbook chapter.  The API has three
levels:

* a strict `Cat`-valued presheaf together with a heterogeneous equivalence over the base;
* a bundled split fibred-category model, still allowing the necessary universe enlargement;
* a bicategorical equivalence when the source already lives in the enlarged owner universe.

The projection-level theorems are the universe-polymorphic owners.  The
`FiberedCategoryOver` specializations remove routine rebundling from downstream applications.
-/

@[expose] public section

universe vC vS uC uS uAux

namespace CategoryTheory

open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.IsFibered.Strictification

section SaturatedOwner

variable {Sₛ : Type (max uC (max vC uAux))}
  [Category.{max vC vS} Sₛ]

end SaturatedOwner

end Functor.IsFibered.Strictification

namespace FiberedCategoryOver.Strictification

end FiberedCategoryOver.Strictification

end CategoryTheory
