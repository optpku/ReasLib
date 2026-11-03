/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Composition
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Transport
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Pushforward comparison along a commuting square

A cleavage of the opposite projection induces composition and equality-transport comparisons
for pushforwards. These give a comparison from the fibre over a commuting square's apex to the
categorical pullback of its two outgoing pushforward functors.
-/

@[expose] public section

open CategoryTheory Limits CategoricalPullback Opposite
open scoped CategoricalPullback

universe u v uF vF

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
