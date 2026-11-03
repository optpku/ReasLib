/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit.Preserves
public import ReasLib.CategoryTheory.Limits.Colimit.Concrete.Finite

/-!
# Representatives in filtered colimits of commutative algebras

This file specializes the generic concrete filtered-colimit API to commutative algebras over a
fixed base ring. It hides the forgetful-functor preservation instance from downstream users.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommAlgCat.FilteredColimits

variable {k : Type u} [CommRing k]
variable {J : Type v} [SmallCategory J] [IsFiltered J] [UnivLE.{v, u}]
variable (F : J ⥤ CommAlgCat.{u} k) [HasColimit F]

end CommAlgCat.FilteredColimits
