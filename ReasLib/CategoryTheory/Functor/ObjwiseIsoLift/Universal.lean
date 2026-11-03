/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.EqToHom
public import ReasLib.CategoryTheory.Functor.ObjwiseIsoLift.Basic

/-!
# Universal property of prescribed objectwise lifts

This file keeps the source-facing uniqueness statement for an objectwise prescribed lift. The
canonical functor and comparison data are owned by `ObjwiseIsoLift.Basic`.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.objwiseIsoLift

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable (F : A ⥤ B)

end CategoryTheory.Functor.objwiseIsoLift
