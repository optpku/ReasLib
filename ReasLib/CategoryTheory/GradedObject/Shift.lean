/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.GradedObject.Instances
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Integer shifts of graded objects

This leaf fixes the canonical unit translation on integer-graded objects.  It makes the shift
structure and its additivity available to generic shifted-Hom constructions without rebuilding
instances in source files.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GradedObject

universe w v u

variable (C : Type u) [Category.{v} C]

/-- Integer-graded objects carry the canonical shift obtained by translating degrees by `1`. -/
@[stacks 09MM]
instance integerHasShift : HasShift (GradedObject ℤ C) ℤ :=
  GradedObject.hasShift (1 : ℤ)

end CategoryTheory.GradedObject
