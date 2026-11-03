/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Sequence.Augmented
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Sequence.Naturality
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp.Map
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of Augmented Right-Derived Windows

Maps of short exact complexes induce maps of the standard low-degree
sequence written directly with `R⁰F` and `R¹F`.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open scoped CategoryTheory ZeroObject

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.cohomological.augmentedWindow

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
  [RF.CommShift ℤ] [RF.IsTriangulated]

end CategoryTheory.Functor.RightDerived.cohomological.augmentedWindow
