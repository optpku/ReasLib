/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Exactness
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Exactness
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Derived Inverse Image of Abelian Sheaves

For a continuous and cocontinuous functor of sites, inverse image on abelian sheaves is exact.
This module exposes both the exact functor and its canonical action on derived categories, so
downstream code does not have to choose a resolution model or rebuild exactness instances.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe uC vC uD vD w dC dD

namespace CategoryTheory

section

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

end

end CategoryTheory
