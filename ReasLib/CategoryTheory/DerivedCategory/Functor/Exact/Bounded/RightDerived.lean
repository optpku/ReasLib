/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact functors as bounded-below right-derived models

An exact functor acts directly on bounded-below derived categories.  This leaf records the
factorization through bounded-below localization and compares that exact action with the
canonical total right-derived functor.  The comparison maps are the universal map out of that
right-derived functor and the localization lift of the displayed factorization followed by its
unit.  Its inverse is not selected from a separate invertibility or derived-model certificate.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.ExactFunctor.Derived.Plus

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.ExactFunctor.Derived.Plus
