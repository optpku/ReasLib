/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.SmallSubcategory.EnoughInjectives
import StacksCheckRecall

@[expose] public section

universe i w v u

open CategoryTheory

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
variable {I : Type i} [Small.{w} I] (X : I → A)

/- Lemma 3.12.1 -/

end CategoryTheory
