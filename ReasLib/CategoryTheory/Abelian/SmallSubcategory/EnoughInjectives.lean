/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.SmallSubcategory
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Small abelian subcategories and enough injectives

This module re-exports small abelian full subcategories with exact inclusion
into an ambient abelian category, together with the theory of injective objects
and the `EnoughInjectives` condition that every object embeds into an injective.
-/

@[expose] public section

universe i w v u

open CategoryTheory

namespace CategoryTheory.SmallAbelianSubcategory

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]

end CategoryTheory.SmallAbelianSubcategory
