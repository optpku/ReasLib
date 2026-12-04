/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.InternalModule
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Imports for sections of sheaves on topoi

This module re-exports the left-exact adjunctions that model morphisms of topoi
and the inverse and direct images of sheaves of modules along such morphisms.
It also exposes products in the category of types and the Mathlib API for
functors that preserve terminal objects. Global sections of a sheaf of types
are morphisms from the terminal sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u₀ v₀ u₁ v₁ w

namespace CategoryTheory.Sheaf

end CategoryTheory.Sheaf

namespace CategoryTheory.MorphismOfTopoiIn

variable {C₀ : Type u₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)

end CategoryTheory.MorphismOfTopoiIn
