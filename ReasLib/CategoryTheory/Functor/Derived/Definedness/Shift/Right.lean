/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Iso
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift

@[expose] public section

/-!
# Shifts on the Domain of a Pointwise Right-Derived Functor

The domain on which pointwise right-derived values exist is shift-stable.  This leaf equips the
restricted functor and its localization factorization with their canonical shift comparisons,
without assuming additive or triangulated structures.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Localization MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasShift D ℤ] [HasShift D' ℤ]
  (F : D ⥤ D') (S : MorphismProperty D)
  [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

namespace Functor.RightDerived.Definedness

namespace Domain

end Domain

namespace functor

end functor

namespace localizationFactorization

end localizationFactorization

namespace facIso

end facIso

end Functor.RightDerived.Definedness

end CategoryTheory
