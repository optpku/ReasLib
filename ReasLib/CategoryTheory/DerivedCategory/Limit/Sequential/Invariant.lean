/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Pro

@[expose] public section

/-!
# Pro-Invariance of Sequential Derived Limit

This module isolates the reusable property that a derived inverse-limit model
sends stagewise pro-isomorphisms to isomorphisms.
@stack 091B
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Pro

end Pro

end CategoryTheory.DerivedLimit
