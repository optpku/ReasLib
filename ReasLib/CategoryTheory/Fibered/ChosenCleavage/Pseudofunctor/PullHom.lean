/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Descent.PullHom

/-!
# Pullback of Hom morphisms for selected fiber pseudofunctors

This module records the total-category calculation obtained by postcomposing a
`pullHom` morphism for the selected fiber pseudofunctor with a selected
cartesian arrow.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Bicategory Opposite
open scoped CategoryTheory.Bicategory

namespace Functor

variable {C : Type u} [Category.{v} C]

end Functor

end CategoryTheory
