/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Computation
public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory

@[expose] public section

/-!
# Comparison for Localizations of Full Subcategories

This leaf specializes the generic localizer-morphism computation API to a full-subcategory
inclusion.  Its statements expose underlying ambient morphisms directly, so downstream users do
not need to unfold the inclusion or the induced localization functor.
-/

noncomputable section

universe v u

namespace CategoryTheory

open Localization ObjectProperty

variable {D : Type u} [Category.{v} D]
  (P : ObjectProperty D) (S : MorphismProperty D)

namespace fullSubcategoryLocalizationFunctor

/-- Stacks 0GSL: the canonical comparison between localizing the full-subcategory inclusion
before and after passing to the induced functor on localizations. -/
@[stacks 0GSL "comparison for a localized full-subcategory inclusion"]
noncomputable abbrev facIso :
    P.ι ⋙ S.Q ≅
      (fullSubcategoryLocalizationSystem P S).Q ⋙
        fullSubcategoryLocalizationFunctor P S :=
  (fullSubcategoryLocalizerMorphism P S).facIso
    (fullSubcategoryLocalizationSystem P S).Q S.Q

namespace facIso

end facIso

end fullSubcategoryLocalizationFunctor

end CategoryTheory
