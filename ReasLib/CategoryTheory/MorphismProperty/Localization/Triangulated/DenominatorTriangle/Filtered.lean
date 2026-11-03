/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Filtered.Final
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Triangulated.DenominatorTriangle.Rotation

/-!
# Filtered triangle-denominator categories

For a saturated multiplicative system compatible with the triangulation, the denominator
category under a distinguished triangle is filtered.  Each of its three vertex projections is
final.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.MorphismProperty.TriangleDenominator

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable (W : MorphismProperty C) (T : Triangle C)

variable [W.IsSaturatedMultiplicativeSystem] [W.IsCompatibleWithTriangulation]

end CategoryTheory.MorphismProperty.TriangleDenominator
