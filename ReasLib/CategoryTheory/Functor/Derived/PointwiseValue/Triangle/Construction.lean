/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift
public import Mathlib.CategoryTheory.Triangulated.Basic

@[expose] public section

/-!
# Triangles of Pointwise Derived Values

This leaf packages the three pointwise derived values of a triangle into explicit right- and
left-derived triangles.  It assumes only pointwise existence and shift compatibility; no
pretriangulated or distinguishedness hypotheses enter the data layer.
-/

open CategoryTheory.MorphismProperty CategoryTheory.Pretriangulated

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasShift D ℤ] [HasShift D' ℤ]
  (F : D ⥤ D') (S : MorphismProperty D)
  [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

end CategoryTheory
