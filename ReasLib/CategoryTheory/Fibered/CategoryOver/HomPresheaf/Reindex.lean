/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing formulas for fiberwise Hom-presheaf maps

This file compares canonical Hom-presheaf values with morphisms between
objects obtained from the selected cleavage, and computes the induced map in
that model.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

namespace Functor

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

end Functor

namespace FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, uS, vS} C}

end FiberedCategoryOver.Hom

end CategoryTheory
