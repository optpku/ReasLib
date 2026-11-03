/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomological Bounds for Pointwise Right-Derived Values

These statements retain only objectwise definedness.  In particular, they apply before a total
right-derived functor has been assembled.
-/

open CategoryTheory ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Value

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

namespace TruncLE

end TruncLE

end CategoryTheory.Functor.RightDerived.Value
