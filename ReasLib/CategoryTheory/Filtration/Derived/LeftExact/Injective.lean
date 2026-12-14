/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact
public import ReasLib.CategoryTheory.Filtration.Derived.Injective

/-! Computation of filtered right-derived functors on filtered-injective complexes. -/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact

variable {A : Type u₁} {B : Type u₂}
  [_root_.CategoryTheory.Category.{v₁} A]
  [_root_.CategoryTheory.Category.{v₂} B]
  [Abelian A] [Abelian B]

variable [HasDerivedCategory (GradedObject ℤ A)]
  [HasDerivedCategory (GradedObject ℤ B)]
variable (T : A ⥤ₗ B)

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact

