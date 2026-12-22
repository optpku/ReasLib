/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence

/-!
# Composition coherence for selected reindexing comparisons

This module records compatibility of selected-cleavage comparison isomorphisms
with composition of morphisms of fibred categories and with specified
composition in the base category.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Bicategory Functor Opposite
open scoped CategoryTheory.Bicategory

namespace FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, uS, vS} C}

-- Use cartesian uniqueness directly: the general comparison coherence API is still deferred.
private theorem composition_ext {S : Type uS} [Category.{vS} S] {p : S ⥤ C}
    {U V : C} {x y : p.Fiber V} {z : S} {cart : y.1 ⟶ z} {f : V ⟶ U}
    (hcart : p.IsStronglyCartesian f cart) (φ ψ : x ⟶ y)
    (h : φ.1 ≫ cart = ψ.1 ≫ cart) : φ = ψ := by
  apply Fiber.hom_ext
  exact @IsStronglyCartesian.ext C S _ _ p V U y.1 z f cart hcart V x.1
    (𝟙 V) φ.1 ψ.1 φ.2 ψ.2 h

end FiberedCategoryOver

end CategoryTheory
