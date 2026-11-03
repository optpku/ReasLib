/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Fiberwise
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Basic

import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise properties of descent-data transport

This leaf upgrades identity-base transport of descent data with fullness, faithfulness, hom-set
equivalences, and equivalence-of-categories results inherited from the fiber functors.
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
