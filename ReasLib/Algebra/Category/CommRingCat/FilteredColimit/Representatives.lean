/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import ReasLib.CategoryTheory.Limits.Colimit.Concrete.Finite

/-!
# Representatives in filtered colimits of commutative rings

This file specializes the generic concrete filtered-colimit API to Mathlib's explicit
mixed-universe colimit cocone for `CommRingCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommRingCat.FilteredColimits

variable {J : Type v} [SmallCategory J] [IsFiltered J]

variable (F : J ⥤ CommRingCat.{max v u})

end CommRingCat.FilteredColimits
