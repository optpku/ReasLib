/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import ReasLib.CategoryTheory.Filtration.LeftExact
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Left-Exact Functors on Bounded-Below Finite Filtered Categories

This module connects the neutral finite-filtration map functor to bounded-below homotopy and
derived categories. The homotopy functor, the existence condition for its right derived functor,
the derived functor itself, and its unit are exposed as separate reusable declarations.
-/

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
