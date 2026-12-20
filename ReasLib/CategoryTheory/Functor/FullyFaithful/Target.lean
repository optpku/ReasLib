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
# Full Faithfulness at a Target Object

Global full faithfulness is stronger than many localization arguments require.  This file records
the targetwise fragment: the maps on all hom-sets whose target is a fixed object are equivalences.
The corresponding identity costructured arrow is then terminal.
-/

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- Explicit inverse data for the maps on all hom-sets whose target is `Y`.

Unlike global `Functor.FullyFaithful`, this is an objectwise condition.  Keeping the inverse as
data lets localization applications supply a canonical model-specific inverse without making a
second choice from a bare bijectivity proof. -/
structure FullyFaithfulTo (F : C ⥤ D) (Y : C) where
  /-- The inverse image of a morphism ending at `F.obj Y`. -/
  preimage {X : C} (f : F.obj X ⟶ F.obj Y) : X ⟶ Y
  /-- Mapping a targetwise preimage recovers the original morphism. -/
  map_preimage {X : C} (f : F.obj X ⟶ F.obj Y) : F.map (preimage f) = f
  /-- Taking the targetwise preimage of a mapped morphism recovers that morphism. -/
  preimage_map {X : C} (f : X ⟶ Y) : preimage (F.map f) = f

namespace FullyFaithfulTo

variable {F : C ⥤ D} {Y : C} (hF : F.FullyFaithfulTo Y)

attribute [simp] map_preimage preimage_map

/-- The targetwise hom-set equivalence carried by `FullyFaithfulTo`. -/
def homEquiv {X : C} : (X ⟶ Y) ≃ (F.obj X ⟶ F.obj Y) where
  toFun := F.map
  invFun := hF.preimage
  left_inv := hF.preimage_map
  right_inv := hF.map_preimage

/-- Global full-faithfulness data restricts to any fixed target object. -/
def ofFullyFaithful (h : F.FullyFaithful) (Y : C) : F.FullyFaithfulTo Y where
  preimage := h.preimage
  map_preimage := h.map_preimage
  preimage_map := h.preimage_map

end FullyFaithfulTo

end CategoryTheory.Functor
