/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass

/-!
# Isomorphism classes of categorical fibre products

A cleavage presents the two-fibre product of fibres of a category cofibered in
groupoids as a categorical pullback of pushforward functors. Projection induces
a comparison with the type-level fibre product of fibrewise isomorphism classes.
-/

@[expose] public section

open CategoryTheory Limits CategoricalPullback
open scoped CategoricalPullback

universe uC vC uF vF

variable {C : Type uC} [Category.{vC} C]
variable {F : Type uF} [Category.{vF} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
