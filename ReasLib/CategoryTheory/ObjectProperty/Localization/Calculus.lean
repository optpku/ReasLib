/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory

@[expose] public section

/-!
# Fraction Calculi on Localized Full Subcategories

An ambient calculus of fractions restricts to a full subcategory when membership in its object
property is inherited in the direction in which the fraction construction introduces a new
object.  The hypotheses use mathlib's canonical `ObjectProperty.InheritedFromSource` and
`ObjectProperty.InheritedFromTarget` interfaces.
-/

universe v u

namespace CategoryTheory

open MorphismProperty ObjectProperty

variable {D : Type u} [Category.{v} D]
  (P : ObjectProperty D) (S : MorphismProperty D)

namespace ObjectProperty.InheritedFromSource

end ObjectProperty.InheritedFromSource

namespace ObjectProperty.InheritedFromTarget

end ObjectProperty.InheritedFromTarget

namespace fullSubcategoryLocalizationSystem

end fullSubcategoryLocalizationSystem

end CategoryTheory
