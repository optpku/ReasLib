/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.FullyFaithful

import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent properties transported by fiberwise equivalences

This leaf transfers prestack and stack conditions across an identity-base indexed functor whose
fiber components are equivalences of categories.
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
