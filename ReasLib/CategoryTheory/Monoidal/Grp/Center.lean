/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.GrpObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {T G : C} [GrpObj G]

/-- A generalized point is central when its commutator with the universal second point is
constantly the unit. -/
def IsCentral (g : T ⟶ G) : Prop :=
  lift (fst T G ≫ g) (snd T G) ≫ commutator G = toUnit (T ⊗ G) ≫ η[G]

end CategoryTheory.GrpObj
