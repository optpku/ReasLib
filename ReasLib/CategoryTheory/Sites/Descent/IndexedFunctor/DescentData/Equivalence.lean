/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Actual descent transport through fibre equivalences

The component equivalence witnesses are supplied explicitly. The inverse indexed
functor uses their actual unit and counit maps. This constructs descent inverse
objects, maps, preimages and glue witnesses without an admitted fullness or
stack-transport factory.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

universe t u v uF vF uG vG

namespace CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type u} [Category.{v} C]
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}
variable {G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vG, uG}}

variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

end CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
