/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.ImageMap
public import ReasLib.CategoryTheory.Filtration.Derived.Projective
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import ReasLib.CategoryTheory.Preadditive.RightExact
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-! Bounded-above filtered derived functors of right-exact functors. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.RightExact

variable {A : Type u₁} {B : Type u₂}
  [_root_.CategoryTheory.Category.{v₁} A]
  [_root_.CategoryTheory.Category.{v₂} B]
  [Abelian A] [Abelian B]

variable [HasDerivedCategory (GradedObject ℤ A)]
  [HasDerivedCategory (GradedObject ℤ B)]

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.RightExact

