/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Local.Comparison.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.Orthogonal.Localization.Comparison

/-!
# Naturality of Comparisons Between Orthogonal Models

This file specializes local and colocal comparison naturality to right- and left-orthogonal
models for the triangulated localization system `P.trW`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P : ObjectProperty C} [P.IsTriangulated]

namespace rightOrthogonal.comparisonIso

end rightOrthogonal.comparisonIso

namespace leftOrthogonal.comparisonIso

end leftOrthogonal.comparisonIso

end CategoryTheory.ObjectProperty
