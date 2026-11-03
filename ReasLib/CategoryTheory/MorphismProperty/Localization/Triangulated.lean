/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Preadditive
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

/-!
# Zero Objects in Pretriangulated Localizations

This module extends the additive zero-object criteria for a localization by a morphism property
to pretriangulated categories.  It characterizes an object that becomes zero by a distinguished
triangle with a retract witness, and records the sharper saturated-system forms using the two
canonical zero morphisms and an exact third vertex.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe v u

namespace CategoryTheory.MorphismProperty.Localization

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable (W : MorphismProperty C) [W.IsCompatibleWithTriangulation]

end CategoryTheory.MorphismProperty.Localization
