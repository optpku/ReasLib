/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor

/-!
# Selected-cleavage reindexing comparisons

This module gives the objectwise comparison between the selected reindexing
functors induced by a morphism of fibred categories.  The choice-free owner is
`CartesianBasedFunctor.Reindex.mapIso`; the declarations here specialize it
along the named bundled choice boundary `FiberedCategoryOver.chosenCleavage`.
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
