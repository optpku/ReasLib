/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.DerivedTotal
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration

/-!
# Filtered Cartan--Eilenberg Abutment Comparisons

This leaf identifies the cohomology of either standard filtered total of a mapped
Cartan--Eilenberg resolution with the cohomology of the corresponding total right-derived value.
The unfiltered comparison remains in `DerivedTotal`.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A} (I : CartanEilenbergResolution K)
variable (F : A ⥤ B) [F.Additive] [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]
variable (Q : HomotopyCategory.Plus A ⥤ E)
variable [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
variable [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
  (HomotopyCategory.Plus.quasiIso A)]

namespace First

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution
