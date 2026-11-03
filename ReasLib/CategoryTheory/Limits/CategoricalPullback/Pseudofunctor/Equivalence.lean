/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pseudofunctor.Lift.Projections
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pseudofunctor.Lift.Hom
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pseudofunctor.Cone
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence for Pointwise Categorical Pullback Cones

This leaf packages projection and lifting into the category-level equivalence for pointwise
categorical pullbacks, including its unit, counit, and equivalence instances.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback Opposite
open scoped CategoricalPullback CategoryTheory.Bicategory

universe uC vC uD vD uE vE uF vF uG vG uH vH uK vK

namespace CategoryTheory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]
variable {u : C ⥤ D} {v : E ⥤ C}
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
variable {H : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{vH, uH}}

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
