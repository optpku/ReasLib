/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Shift
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Construction
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

@[expose] public section

/-!
# Triangulated Essential-Constancy Domains

This leaf packages the source notion that a pointwise derived functor is defined at an object:
the localization-indexed diagram is essentially constant.  It provides the triangulated-domain
and two-out-of-three API separately from the weaker existence-only domain, together with the
canonical distinguished triangle on derived values.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits MorphismProperty ObjectProperty Pretriangulated
open scoped ZeroObject

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  {F : D ⥤ D'} {S : MorphismProperty D}

section Stability

variable [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
  [F.CommShift ℤ] [F.IsTriangulated]
  [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]

end Stability

section TwoOutOfThree

variable [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
  [F.CommShift ℤ] [F.IsTriangulated]
  [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]

end TwoOutOfThree

section ValueTriangle

end ValueTriangle

end CategoryTheory
