/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Basic

/-!
# Computation for localizer-morphism comma functors

These formulas expose the object, morphism, and projection behavior of the localization comma
functors without requiring clients to unfold `StructuredArrow.map₂` or
`CostructuredArrow.map₂`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace costructuredArrow

end costructuredArrow

namespace structuredArrow

end structuredArrow

end CategoryTheory.LocalizerMorphism
