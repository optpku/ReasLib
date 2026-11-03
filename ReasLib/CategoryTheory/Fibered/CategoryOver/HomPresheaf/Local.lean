/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Localization
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.LocallySurjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local properties of Hom-presheaf maps

This module specializes the isomorphism-invariant API for canonical
Hom-presheaf maps to the local equivalences of a Grothendieck topology.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

namespace FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, uS, vS} C}

end FiberedCategoryOver.Hom

end CategoryTheory
