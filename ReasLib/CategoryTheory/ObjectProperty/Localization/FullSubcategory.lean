/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Basic

@[expose] public section

/-!
# Localizing Full Subcategories

This leaf owns the restriction of a morphism property to the full subcategory cut out by an
object property, together with the canonical comparison functor on localizations.  It is stated
for arbitrary categories and morphism properties, so applications to derived functors and
triangulated categories need not own parallel copies of this data.
-/

universe v u

namespace CategoryTheory

open Localization MorphismProperty ObjectProperty

variable {D : Type u} [Category.{v} D]
  (P : ObjectProperty D) (S : MorphismProperty D)

/-- The morphism property on `P.FullSubcategory` obtained by restricting `S` along the
inclusion `P.ι`. -/
@[stacks 0GSL]
abbrev fullSubcategoryLocalizationSystem : MorphismProperty P.FullSubcategory :=
  S.inverseImage P.ι

namespace fullSubcategoryLocalizationSystem

end fullSubcategoryLocalizationSystem

/-- The localizer morphism induced by the inclusion `P.ι : P.FullSubcategory ⥤ D`. -/
@[stacks 0GSL]
abbrev fullSubcategoryLocalizerMorphism :
    LocalizerMorphism (fullSubcategoryLocalizationSystem P S) S :=
  LocalizerMorphism.ofEq rfl

namespace fullSubcategoryLocalizerMorphism.functor

end fullSubcategoryLocalizerMorphism.functor

/-- The canonical functor from the localization of the restricted full subcategory to the
localization of the ambient category. -/
@[stacks 0GSL]
noncomputable abbrev fullSubcategoryLocalizationFunctor :
    (fullSubcategoryLocalizationSystem P S).Localization ⥤ S.Localization :=
  (fullSubcategoryLocalizerMorphism P S).localizedFunctor
    (fullSubcategoryLocalizationSystem P S).Q S.Q

end CategoryTheory
