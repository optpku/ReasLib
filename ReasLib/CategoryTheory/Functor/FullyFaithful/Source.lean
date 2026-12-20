/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

@[expose] public section

/-!
# Full Faithfulness at a Source Object

This is the sourcewise dual of `Functor.FullyFaithfulTo`: only hom-sets whose source is a fixed
object are required.  The corresponding identity structured arrow is initial.
-/

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- Explicit inverse data for the maps on all hom-sets whose source is `X`.

This objectwise owner is the sourcewise dual of `Functor.FullyFaithfulTo` and avoids choosing an
inverse again from a bare bijectivity proof. -/
structure FullyFaithfulFrom (F : C ⥤ D) (X : C) where
  /-- The inverse image of a morphism starting at `F.obj X`. -/
  preimage {Y : C} (f : F.obj X ⟶ F.obj Y) : X ⟶ Y
  /-- Mapping a sourcewise preimage recovers the original morphism. -/
  map_preimage {Y : C} (f : F.obj X ⟶ F.obj Y) : F.map (preimage f) = f
  /-- Taking the sourcewise preimage of a mapped morphism recovers that morphism. -/
  preimage_map {Y : C} (f : X ⟶ Y) : preimage (F.map f) = f

namespace FullyFaithfulFrom

variable {F : C ⥤ D} {X : C} (hF : F.FullyFaithfulFrom X)

attribute [simp] map_preimage preimage_map

/-- The sourcewise hom-set equivalence carried by `FullyFaithfulFrom`. -/
def homEquiv {Y : C} : (X ⟶ Y) ≃ (F.obj X ⟶ F.obj Y) where
  toFun := F.map
  invFun := hF.preimage
  left_inv := hF.preimage_map
  right_inv := hF.map_preimage

/-- Global full-faithfulness data restricts to any fixed source object. -/
def ofFullyFaithful (h : F.FullyFaithful) (X : C) : F.FullyFaithfulFrom X where
  preimage := h.preimage
  map_preimage := h.map_preimage
  preimage_map := h.preimage_map

end FullyFaithfulFrom

end CategoryTheory.Functor
