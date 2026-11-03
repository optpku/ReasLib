/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Left identity for categorical pullbacks

The second projection from `(Functor.id C) ⊡ G` is an equivalence. This leaf owns its explicit
inverse and the strict projection equations; equivalence data and computation rules live in
separate leaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory.Limits.CategoricalPullback.LeftIdentity

universe vB vC uB uC

variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace InverseImplementation

end InverseImplementation

end CategoryTheory.Limits.CategoricalPullback.LeftIdentity
