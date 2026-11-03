/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.GradedObject.Shift
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Category
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The shifted-Hom grading of integer-graded objects

This leaf specializes the generic shifted-Hom construction to the canonical unit translation on
integer-graded objects. Fixing the scalar ring to `ℤ` makes the grading canonical and suitable for
typeclass inference.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GradedObject.ShiftedHom

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

end CategoryTheory.GradedObject.ShiftedHom
