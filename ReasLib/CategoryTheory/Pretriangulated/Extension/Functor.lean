/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Map
public import ReasLib.CategoryTheory.Pretriangulated.Extension.Interval
public import ReasLib.CategoryTheory.Pretriangulated.Extension.Stage

@[expose] public section

/-!
# Functoriality of Extension Constructions

This leaf gives image-comparison maps for shifts, extension products, and
additive extension stages. Generic object-property mapping comparisons are
owned by `ReasLib.CategoryTheory.ObjectProperty.Map`.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

section

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
variable {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ]
variable (F : C ⥤ D) [F.CommShift ℤ]

end

section

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (F : C ⥤ D) [F.CommShift ℤ] [Functor.IsTriangulated F]

end

end CategoryTheory.ObjectProperty
