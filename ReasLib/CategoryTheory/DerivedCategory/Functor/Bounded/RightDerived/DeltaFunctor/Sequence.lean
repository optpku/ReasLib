/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Connecting
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact Windows of Bounded-Below Right Derived Functors

The standard six-term window is stated directly with the degree functors
`RⁿF` and their connecting map. Its data is constructed explicitly rather
than transported through an equality of functors.
-/

open CategoryTheory
open CategoryTheory.ComposableArrows
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.cohomological

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
  [RF.CommShift ℤ] [RF.IsTriangulated]

end CategoryTheory.Functor.RightDerived.cohomological
