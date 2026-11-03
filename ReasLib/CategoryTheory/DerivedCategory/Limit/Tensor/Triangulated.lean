/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Tensor

@[expose] public section

/-!
# Triangulated Tensor-Derived-Limit Functors

@stack 08U1

This leaf records shift and distinguished-triangle APIs for the fixed-factor
tensor-derived-limit composites.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe wA wSys v u

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]
variable [MonoidalPreadditive (SequentialInverseSystem A)]
variable [∀ (K L : CochainComplex (SequentialInverseSystem A) ℤ),
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (SequentialInverseSystem A)) (up ℤ)]
variable [HasLimitsOfShape ℕᵒᵖ A]
variable [(lim : SequentialInverseSystem A ⥤ A).Additive]
variable [HasDerivedFunctor A]

end CategoryTheory.DerivedLimit
