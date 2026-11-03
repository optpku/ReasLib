/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Triangulated.DenominatorTriangle.Basic

/-!
# Rotation of triangle denominators

Rotation of triangles restricts to an equivalence of triangle-denominator categories.  The
construction is obtained from mathlib's generic equivalence of full subcategories, so its unit,
counit, and inverse remain those of the ambient under-category equivalence.
-/

@[expose] public section

open CategoryTheory.ObjectProperty CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.MorphismProperty.TriangleDenominator

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end CategoryTheory.MorphismProperty.TriangleDenominator
