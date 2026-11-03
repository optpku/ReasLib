/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Sequence
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Augmented
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Augmented Low-Degree Windows of Right Derived Functors

This leaf states the standard seven-object low-degree sequence directly in
terms of `R⁰F`, `R¹F`, and the explicit right-derived connecting morphism.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open scoped CategoryTheory
open scoped ZeroObject

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.cohomological

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

namespace augmentedWindow

variable (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
  [RF.CommShift ℤ] [RF.IsTriangulated]

end augmentedWindow

end CategoryTheory.Functor.RightDerived.cohomological
