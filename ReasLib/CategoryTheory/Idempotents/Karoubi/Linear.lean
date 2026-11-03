/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Idempotents.Karoubi

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {P Q : Karoubi C}

end CategoryTheory.Idempotents.Karoubi
