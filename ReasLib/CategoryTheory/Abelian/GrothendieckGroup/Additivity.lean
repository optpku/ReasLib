/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Additivity in Abelian Grothendieck Groups

This file collects representation-independent consequences of the short-exact relations defining
the Grothendieck group of an abelian category.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject

universe u v

namespace CategoryTheory.AbelianK0

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.AbelianK0
