/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.FilteredColimits
public import ReasLib.CategoryTheory.Sites.Precoverage.Cardinality

/-!
# Cardinal-filtered colimits of sheaves

The finite and quasi-compact APIs in `Sites.FilteredColimits` address ordinary filtered
colimits.  This leaf owns the independent cardinal-filtered version, whose site hypothesis is
that covering presieves admit cardinally small generating families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe wκ wI z v u

namespace CategoryTheory.Sites.FilteredColimitSections

variable {C : Type u} [Category.{v} C] {K : Coverage C}
variable {I : Type wI} [Category I]
variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
variable [HasWeakSheafify K.toGrothendieck (Type (max u v z))]

end CategoryTheory.Sites.FilteredColimitSections
