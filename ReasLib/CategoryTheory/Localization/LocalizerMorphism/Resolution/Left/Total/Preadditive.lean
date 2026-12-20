/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Basic
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Total
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# Preadditive Total Categories of Left Resolutions

The comma-category presentation makes the total category preadditive without a custom instance.
This leaf records only the projection and dependent-map computations that downstream users need.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.LeftResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  [Preadditive C₁] [Preadditive C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} [Φ.functor.Additive]

namespace Total

end Total

namespace Map

variable {X Y : C₂} {f g : X ⟶ Y}
  {R : Φ.LeftResolution X} {S : Φ.LeftResolution Y}

end Map

#guard_msgs(drop info) in
#synth Preadditive (Total Φ)
#guard_msgs(drop info) in
#synth (Total.baseFunctor Φ).Additive
#guard_msgs(drop info) in
#synth (Total.modelFunctor Φ).Additive

end CategoryTheory.LocalizerMorphism.LeftResolution
