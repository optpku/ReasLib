/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Morphism.Reindex
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence

/-!
# Transport of selected reindexing comparisons along owner isomorphisms

The declarations in this module are the `2`-cell-level transport API for
selected reindexing comparisons.  They are independent of the construction of
the induced strong transformation.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Bicategory Functor Opposite
open scoped CategoryTheory.Bicategory

namespace FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, uS, vS} C}

end FiberedCategoryOver

end CategoryTheory
