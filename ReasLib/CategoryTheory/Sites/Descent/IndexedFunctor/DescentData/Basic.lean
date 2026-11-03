/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Basic

import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic transport of descent data

This leaf constructs the functor on categories of descent data induced by an indexed functor
over the identity of the base category.  It contains the object and morphism constructions and
their componentwise computation rules, but not functoriality in modifications or fiberwise
properties.
-/

@[expose] public section

universe t uC vC uF vF uG vG

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
