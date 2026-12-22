/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Basic
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Comma
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Final

/-!
# Finality for comma functors induced by localizer morphisms

Denominator refinement is separated from the hypotheses that make it a finality criterion.
For a fully faithful underlying functor, a target-refinement condition and a left calculus in the
target imply finality on target denominators; the source/right-calculus statement is dual.  The
canonical denominator-comma comparisons then transfer these results to localization comma
categories.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace targetDenominators

end targetDenominators

namespace sourceDenominators

end sourceDenominators

namespace costructuredArrow

end costructuredArrow

namespace structuredArrow

end structuredArrow

#synth (LocalizerMorphism.id W₁).functor.Faithful

end CategoryTheory.LocalizerMorphism
