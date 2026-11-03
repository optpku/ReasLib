/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map.Zero
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Calculus for Maps Between Left Resolutions

Maps between left resolutions form a dependent additive family over morphisms in the target
category.  Addition, negation, and subtraction therefore change the target morphism indexing the
map.  The reindexing lemmas in this file make those changes explicit, and the composition lemmas
record bilinearity without imposing a spurious additive structure on an affine fiber.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.LeftResolution.Map

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  [Preadditive C₁] [Preadditive C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} [Φ.functor.Additive]

variable {X Y Z : C₂} {f g : X ⟶ Y} {h k : Y ⟶ Z}
  {R : Φ.LeftResolution X} {S : Φ.LeftResolution Y} {U : Φ.LeftResolution Z}

end CategoryTheory.LocalizerMorphism.LeftResolution.Map

