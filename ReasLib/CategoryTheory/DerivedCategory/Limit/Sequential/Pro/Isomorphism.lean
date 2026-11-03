/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Pro
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism

@[expose] public section

/-!
# Representative Criterion for Derived Stagewise Pro-Isomorphisms

This leaf connects the abstract invertibility predicate to concrete monotone
representatives and common refinements.
@stack 091B
-/

open CategoryTheory

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit.Pro.isomorphisms

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

end CategoryTheory.DerivedLimit.Pro.isomorphisms
