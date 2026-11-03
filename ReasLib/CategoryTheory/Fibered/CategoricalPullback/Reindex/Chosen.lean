/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Chosen
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Reindex.Explicit.Naturality
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic

/-!
# Chosen reindexing comparison for categorical-pullback fibers

This is the `Functor.IsFibered` specialization of the explicit reindexing
comparison. The explicit module remains the canonical owner of the concrete
cartesian construction and choice-free coherence data.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor

namespace Limits.CategoricalPullback.Reindex.chosen

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Limits.CategoricalPullback.Reindex.chosen

end CategoryTheory
