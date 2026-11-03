/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Preadditive Localizer Morphisms

This file records the additive functor instances carried by the standard constructors for
localizer morphisms.  Naming these definally evident instances keeps downstream resolution APIs
independent of unfolding choices made by typeclass search.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {W₃ : MorphismProperty C₃}

namespace id

end id

namespace ofEq

end ofEq

namespace ofLE

end ofLE

namespace comp

end comp

end CategoryTheory.LocalizerMorphism
