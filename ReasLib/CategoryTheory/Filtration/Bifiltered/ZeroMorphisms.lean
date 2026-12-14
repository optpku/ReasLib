/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Bifiltered.Category
public import ReasLib.CategoryTheory.Filtration.ZeroMorphisms

@[expose] public section

/-!
# Zero morphisms of bifiltered objects

When the ambient category has zero morphisms, bifiltered objects inherit zero morphisms and all
three forgetful functors preserve them.
-/

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.BifilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The zero underlying morphism preserves the first filtration. -/
theorem zero_preservesFirst (X Y : BifilteredObject C) (i : ℤ) :
    (Y.firstFiltration.stage i).Factors
      ((X.firstFiltration.stage i).arrow ≫ (0 : X.obj ⟶ Y.obj)) := by
  exact DecreasingFilteredObject.zero_preserves X.firstObj Y.firstObj i

/-- The zero underlying morphism preserves the second filtration. -/
theorem zero_preservesSecond (X Y : BifilteredObject C) (i : ℤ) :
    (Y.secondFiltration.stage i).Factors
      ((X.secondFiltration.stage i).arrow ≫ (0 : X.obj ⟶ Y.obj)) := by
  exact DecreasingFilteredObject.zero_preserves X.secondObj Y.secondObj i

end CategoryTheory.BifilteredObject
