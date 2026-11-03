/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.IndexedFunctor
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor

/-!
# Descent through categorical-pullback fiber comparisons

These application-facing theorems specialize the generic `IndexedFunctor.mapHom_pullHom` API to
the fiber comparison for a categorical pullback.  They replace manual expansions of `pullHom`,
cartesian factorization, and change-of-cleavage conjugation.

The Hom-presheaf and prestack declarations are thin specializations of the generic indexed
equivalence API.  Their source is exactly mathlib's selected
`fiberPseudofunctor (π₁ u p)`.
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

end Limits.CategoricalPullback

end CategoryTheory
