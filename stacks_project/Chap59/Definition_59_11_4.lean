/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Abelian
import StacksCheckRecall
import ReasLib.CategoryTheory.Sites.SheafCategory

@[expose] public section

open CategoryTheory

universe w v u

variable (C : Type u) [Category.{v} C]
variable (J : GrothendieckTopology C)

/- Definition 59.11.4 (1): `Sh(C)` is the category of sheaves of sets on the site `(C, J)`. -/

/- Definition 59.11.4 (2): `Ab(C)` is the category of abelian sheaves on the site `(C, J)`. -/

