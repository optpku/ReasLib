/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
/-! # Specified K-injective models and supplied total right-derived functors -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits ComplexShape
noncomputable section
namespace CategoryTheory.Functor.KInjectiveModel
universe w uA vA uB vB uC vC wA wB wC
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C]

end CategoryTheory.Functor.KInjectiveModel
