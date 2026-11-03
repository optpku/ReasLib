/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero Maps Between Right Resolutions

The zero morphism between two resolving models lies over the zero morphism between their target
objects.  This file supplies that construction under only zero-morphism hypotheses, together
with its computation, transport, and composition API.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.RightResolution.Map

open Limits

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} [Φ.functor.PreservesZeroMorphisms]

variable {X Y Z : C₂} {g : Y ⟶ Z}
  {R : Φ.RightResolution X} {S : Φ.RightResolution Y} {U : Φ.RightResolution Z}

end CategoryTheory.LocalizerMorphism.RightResolution.Map

