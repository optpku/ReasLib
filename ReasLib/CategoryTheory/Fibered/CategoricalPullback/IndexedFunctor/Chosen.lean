/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.IndexedFunctor.Explicit
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Chosen
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Reindex.Chosen
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor

/-!
# Chosen indexed fiber comparison for a categorical pullback

This is the application-facing specialization of the explicit indexed fiber
comparison to `Functor.Cleavage.ofIsFibered`.  The explicit module remains
the owner of the concrete construction and its choice-free coherence data.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

namespace Indexed.chosen

end Indexed.chosen

end Limits.CategoricalPullback

end CategoryTheory
