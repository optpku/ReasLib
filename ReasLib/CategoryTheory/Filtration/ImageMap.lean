/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.FinitePreadditive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Image filtrations under additive functors between abelian categories. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject

variable {A : Type u₁} {B : Type u₂}
  [_root_.CategoryTheory.Category.{v₁} A] [_root_.CategoryTheory.Category.{v₂} B]
  [Abelian A] [Abelian B]
variable (F : A ⥤ B) [F.Additive]

namespace Finite

end Finite
end CategoryTheory.DecreasingFilteredObject
