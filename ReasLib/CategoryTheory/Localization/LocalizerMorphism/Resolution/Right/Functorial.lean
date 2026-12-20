/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial Right Resolutions Along a Functor

Rather than requiring chosen resolutions for every object of a target category, this file
packages a coherent choice only along a specified functor.  Its action on morphisms is exposed as
a map of right resolutions over the corresponding target morphism.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.LocalizerMorphism.RightResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

/-- A functorial choice of right resolutions along `F`. -/
@[stacks 0GSL "functorial right resolutions along a functor"]
structure FunctorialAlong (Φ : LocalizerMorphism W₁ W₂)
    {D : Type u₃} [Category.{v₃} D] (F : D ⥤ C₂) where
  /-- The functor of resolving models. -/
  model : D ⥤ C₁
  /-- The natural family of comparisons into the images of the resolving models. -/
  comparison : F ⟶ model ⋙ Φ.functor
  /-- Every comparison belongs to the target localization system. -/
  comparison_mem (X : D) : W₂ (comparison.app X)

namespace FunctorialAlong

variable {Φ : LocalizerMorphism W₁ W₂}
  {D : Type u₃} [Category.{v₃} D] {F : D ⥤ C₂}

/-- The right resolution selected at an object of the indexing category. -/
@[stacks 0GSL "right resolution selected by functorial data"]
def resolution (R : FunctorialAlong Φ F) (X : D) : Φ.RightResolution (F.obj X) where
  X₁ := R.model.obj X
  w := R.comparison.app X
  hw := R.comparison_mem X

end FunctorialAlong

/-- A functorial choice of right resolutions for all objects of the target category. -/
@[stacks 0GSL "functorial right resolutions"]
abbrev Functorial (Φ : LocalizerMorphism W₁ W₂) :=
  FunctorialAlong Φ (Functor.id C₂)

end CategoryTheory.LocalizerMorphism.RightResolution
