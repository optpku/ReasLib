/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Triangulated
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Triangulated.Kernel
public import ReasLib.CategoryTheory.MorphismProperty.Triangulated.InverseImage
public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift

@[expose] public section

/-!
# Triangulated Localizations of Full Subcategories

This leaf supplies the triangulated structure carried by a denominator-restricted full
subcategory.  The statements are independent of derived functors: the latter only specialize
the object property `P` and the morphism property `S`.
-/

universe v u

namespace CategoryTheory

open Limits Localization MorphismProperty ObjectProperty Pretriangulated

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (P : ObjectProperty D) [P.IsTriangulated]
  (S : MorphismProperty D)

namespace fullSubcategoryLocalizerMorphism.functor

end fullSubcategoryLocalizerMorphism.functor

namespace fullSubcategoryLocalizationSystem

end fullSubcategoryLocalizationSystem

end CategoryTheory
