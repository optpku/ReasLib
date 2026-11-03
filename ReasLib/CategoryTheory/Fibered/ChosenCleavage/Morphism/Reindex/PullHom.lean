/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex.PullHom
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Morphism.Reindex

/-!
# Pullback coherence for selected reindexing comparisons

This module specializes the explicit-cleavage `pullHom` coherence of a
cartesian based functor to the standard selected cleavages of fibred
categories.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

namespace FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, uS, vS} C}

end FiberedCategoryOver

end CategoryTheory
