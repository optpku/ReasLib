/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pseudofunctor.Lift.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection Comparisons for Pointwise Categorical Pullback Lifts

This leaf identifies both indexed projections of a universal pointwise-pullback lift with its
input indexed functors. The cospan may lie over an arbitrary functor `u : C ⥤ D`, and the cone
may lie over an arbitrary functor `v : E ⥤ C`.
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
variable {K : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{vK, uK}}

namespace Pullback.Lift.Fst

end Pullback.Lift.Fst

namespace Pullback.Lift.Snd

end Pullback.Lift.Snd

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
