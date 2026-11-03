/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Morphism.Naturality

/-!
# Strong transformations of selected fiber pseudofunctors

A morphism of fibred categories acts on selected fiber pseudofunctors by a
strong transformation.  This module owns that action and its computation and
coherence API.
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
