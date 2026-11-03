/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.Functor.Additive.Constant
public import ReasLib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Tensor Products and Sequential Derived Limits

This leaf owns the two variable-fixed composites formed from the derived
constant-diagram functor, fixed-factor derived tensoring, and the total right
derived sequential inverse limit. The construction is independent of any
particular coefficient category.
@stack 091J
@stack 091K
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit

section

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]
variable [MonoidalCategory A]
variable [h_monoidalPreadditive : MonoidalPreadditive (SequentialInverseSystem A)]
variable [∀ (K L : CochainComplex (SequentialInverseSystem A) ℤ),
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (SequentialInverseSystem A)) (up ℤ)]
variable [HasLimitsOfShape ℕᵒᵖ A]
variable [h_lim_additive : (lim : SequentialInverseSystem A ⥤ A).Additive]
variable [h_derivedFunctor : HasDerivedFunctor A]

end

end CategoryTheory.DerivedLimit
