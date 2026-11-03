/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Fiberwise
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Equivalence
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Reindex.Explicit.Naturality
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction

/-!
# Explicit indexed fiber comparison for a categorical pullback

For a specified cleavage on the right leg, the first projection of a
categorical pullback induces a fiberwise equivalence compatible with every
reindexing functor. This is the choice-explicit owner of that indexed
comparison. The selected-cleavage and canonical-pseudofunctor specializations
are layered in sibling modules.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Limits.CategoricalPullback.Indexed.explicit

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Limits.CategoricalPullback.Indexed.explicit

end CategoryTheory
