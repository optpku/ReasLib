/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monotonicity of Localizers on Full Subcategories

An inclusion of object properties induces a localizer morphism between the corresponding
restricted systems.  A simultaneous inclusion of denominator systems is obtained by first
weakening the denominator and then enlarging the full subcategory.
-/

@[expose] public section

universe v u

namespace CategoryTheory.fullSubcategoryLocalizerMorphism

open MorphismProperty ObjectProperty

variable {D : Type u} [Category.{v} D]
  {P Q : ObjectProperty D} {S T : MorphismProperty D}

/-- Enlarge the object property while keeping the ambient denominator system fixed.  This
localizer morphism is induced by the full-subcategory inclusion. -/
@[stacks 0GSL "monotonicity of localized full subcategories"]
abbrev ofLE (S : MorphismProperty D) (hP : P ≤ Q) :
    LocalizerMorphism (fullSubcategoryLocalizationSystem P S)
      (fullSubcategoryLocalizationSystem Q S) :=
  LocalizerMorphism.ofEq (F := P.ιOfLE hP) rfl

/-- Simultaneously enlarge the object property and the ambient denominator system. -/
@[stacks 0GSL "two-variable monotonicity of localized full subcategories"]
abbrev mapOfLE (hP : P ≤ Q) (hS : S ≤ T) :
    LocalizerMorphism (fullSubcategoryLocalizationSystem P S)
      (fullSubcategoryLocalizationSystem Q T) :=
  (LocalizerMorphism.ofLE (MorphismProperty.monotone_inverseImage P.ι hS)).comp
    (ofLE T hP)

namespace mapOfLE

end mapOfLE

end CategoryTheory.fullSubcategoryLocalizerMorphism
