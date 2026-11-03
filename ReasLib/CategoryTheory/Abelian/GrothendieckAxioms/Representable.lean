/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.CategoryTheory.Adjunction.Representability
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Representable presheaves on Grothendieck abelian categories

For a `Type`-valued presheaf on a Grothendieck abelian category, preservation of
limits is equivalent to representability.
-/

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.IsGrothendieckAbelian.Representable

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]

end CategoryTheory.IsGrothendieckAbelian.Representable
