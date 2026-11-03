/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Calculus

@[expose] public section

/-!
# Denominator Covers of Full Subcategories

This file expresses the two denominator-cover conditions for a full subcategory using mathlib's
`LocalizerMorphism.HasLeftResolutions` and `LocalizerMorphism.HasRightResolutions` interfaces.
Under saturation, either variance makes the induced localization functor an equivalence.  The
`_iff` bridges relate the standard resolution API to elementary full-subcategory formulations.
-/

universe v u

namespace CategoryTheory

open Localization MorphismProperty ObjectProperty

variable {D : Type u} [Category.{v} D]
  (P : ObjectProperty D) (S : MorphismProperty D)

namespace fullSubcategoryLocalizerMorphism

end fullSubcategoryLocalizerMorphism

namespace fullSubcategoryLocalizationSystem.cover

end fullSubcategoryLocalizationSystem.cover

namespace fullSubcategoryLocalizationFunctor.cover

end fullSubcategoryLocalizationFunctor.cover

namespace fullSubcategoryLocalizerMorphism.cover

end fullSubcategoryLocalizerMorphism.cover

end CategoryTheory
