/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.UpperResolution.Colimit
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedAbove
public import ReasLib.CategoryTheory.Preadditive.RightExact

@[expose] public section

/-!
# Left Derived Functors from Upper-Resolution Towers

This leaf promotes the bounded computation API from
`Functor.IsBoundedAboveAcyclicClass` along compatible upper-resolution towers.
Exact sequential colimits make their colimit objects compute the unbounded
left derived functor.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CochainComplex.UpperTruncation.Resolution

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {P : ObjectProperty A} {K : CochainComplex A ℤ}
variable [HasColimitsOfShape ℕ B] [HasExactColimitsOfShape ℕ B]

end CochainComplex.UpperTruncation.Resolution

namespace CategoryTheory.Functor.IsBoundedAboveAcyclicClass

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {F : A ⥤ B} [F.Additive]
variable {P : ObjectProperty A}
  [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
variable [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
variable [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
variable [PreservesColimitsOfShape ℕ F]

end CategoryTheory.Functor.IsBoundedAboveAcyclicClass

namespace CategoryTheory.Functor.IsBoundedAboveAcyclicClass

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {F : A ⥤ B} [PreservesFiniteColimits F]
variable {P : ObjectProperty A}
  [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
variable [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
variable [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
variable [PreservesColimitsOfShape ℕ F]

end CategoryTheory.Functor.IsBoundedAboveAcyclicClass
